module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
public import QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Appendix B Lemma 3 third-moment contraction bounds and refined variance constants

[EquatStabSh25], Appendix B Eqs. (B1)–(B18) and Appendix E.2 Eqs. (E11)–(E34),
decompose the complex and real third equatorial projector moments into five
three-copy operators `C⁽ⁱ⁾`–`C⁽ᵛ⁾`, prove the five contraction bounds (Lemma 3:
coefficients `1, 7, 6, 3, 7`), and derive the sharper equatorial second-moment
bounds `14 tr(O₀²)` (ESPOVM) and `13 tr(O₀²)` (RESPOVM), improving the complex
paired variance constant from `19` to `15`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder
open Finset Matrix
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMixedQuad
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentBounds

section ThreeCopyOperators

variable {J : Type} [Fintype J]

/-- Three-copy tensor product `A ⊗ B ⊗ C` in the computational product basis `Fin 3 → J`. -/
def tensor3 (A B C : Matrix J J ℂ) : Matrix (Fin 3 → J) (Fin 3 → J) ℂ :=
  Matrix.of fun x y => A (x 0) (y 0) * B (x 1) (y 1) * C (x 2) (y 2)

/-- Appendix B, Eq. (B3) (first definition): `C⁽ⁱ⁾ = ∑_x |xxx⟩⟨xxx|`. -/
def opC1 (J : Type) [Fintype J] : Matrix (Fin 3 → J) (Fin 3 → J) ℂ :=
  Matrix.of fun x y =>
    ∑ a : J, if x = ![a, a, a] ∧ y = ![a, a, a] then 1 else 0

/-- Appendix B, Eq. (B3): `C⁽ⁱⁱ⁾ = ∑_{x,y} (|yxx⟩+|xyx⟩+|xxy⟩)(⟨yxx|+⟨xyx|+⟨xxy|)`. -/
def opC2 (J : Type) [Fintype J] : Matrix (Fin 3 → J) (Fin 3 → J) ℂ :=
  Matrix.of fun x y =>
    ∑ a : J, ∑ b : J,
      ((if x = ![b, a, a] then (1 : ℂ) else 0) +
        (if x = ![a, b, a] then 1 else 0) +
        (if x = ![a, a, b] then 1 else 0)) *
      ((if y = ![b, a, a] then (1 : ℂ) else 0) +
        (if y = ![a, b, a] then 1 else 0) +
        (if y = ![a, a, b] then 1 else 0))

/-- Appendix B, Eq. (B4): `C⁽ⁱⁱⁱ⁾ = ∑_{x,y} [(|yxx⟩+|xyx⟩+|xxy⟩)⟨yyy| + |yyy⟩(⟨yxx|+⟨xyx|+⟨xxy|)]`. -/
def opC3 (J : Type) [Fintype J] : Matrix (Fin 3 → J) (Fin 3 → J) ℂ :=
  Matrix.of fun x y =>
    ∑ a : J, ∑ b : J,
      (((if x = ![b, a, a] then (1 : ℂ) else 0) +
          (if x = ![a, b, a] then 1 else 0) +
          (if x = ![a, a, b] then 1 else 0)) *
        (if y = ![b, b, b] then 1 else 0) +
      (if x = ![b, b, b] then (1 : ℂ) else 0) *
        ((if y = ![b, a, a] then (1 : ℂ) else 0) +
          (if y = ![a, b, a] then 1 else 0) +
          (if y = ![a, a, b] then 1 else 0)))

/-- Appendix B, Eq. (B5): `C⁽ⁱᵛ⁾ = ∑_{x,y,z} |xyz⟩(⟨xyz|+⟨zxy|+⟨yzx|+⟨yxz|+⟨xzy|+⟨zyx|)`. -/
def opC4 (J : Type) [Fintype J] : Matrix (Fin 3 → J) (Fin 3 → J) ℂ :=
  Matrix.of fun x y =>
    ∑ a : J, ∑ b : J, ∑ c : J,
      (if x = ![a, b, c] then (1 : ℂ) else 0) *
        ((if y = ![a, b, c] then (1 : ℂ) else 0) +
          (if y = ![c, a, b] then 1 else 0) +
          (if y = ![b, c, a] then 1 else 0) +
          (if y = ![b, a, c] then 1 else 0) +
          (if y = ![a, c, b] then 1 else 0) +
          (if y = ![c, b, a] then 1 else 0))

/-- Appendix B, Eq. (B6): `C⁽ᵛ⁾ = ∑_{x,y,z} (|xxz⟩+|xzx⟩+|zxx⟩)(⟨yyz|+⟨yzy|+⟨zyy|)`. -/
def opC5 (J : Type) [Fintype J] : Matrix (Fin 3 → J) (Fin 3 → J) ℂ :=
  Matrix.of fun x y =>
    ∑ a : J, ∑ b : J, ∑ c : J,
      ((if x = ![a, a, c] then (1 : ℂ) else 0) +
        (if x = ![a, c, a] then 1 else 0) +
        (if x = ![c, a, a] then 1 else 0)) *
      ((if y = ![b, b, c] then (1 : ℂ) else 0) +
        (if y = ![b, c, b] then 1 else 0) +
        (if y = ![c, b, b] then 1 else 0))

private theorem trace_op_tensor3 (M : Matrix (Fin 3 → J) (Fin 3 → J) ℂ) (A B C : Matrix J J ℂ) :
    (M * tensor3 A B C).trace =
      ∑ x : Fin 3 → J, ∑ y : Fin 3 → J,
        M x y * (A (y 0) (x 0) * B (y 1) (x 1) * C (y 2) (x 2)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensor3, Matrix.of_apply]

private theorem eval_sum_basis_term (u v : Fin 3 → J) (f : (Fin 3 → J) → (Fin 3 → J) → ℂ) :
    (∑ x : Fin 3 → J, ∑ y : Fin 3 → J,
        ((if x = u then (1 : ℂ) else 0) * (if y = v then 1 else 0)) * f x y) =
      f u v := by
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro y _ hyv; simp [hyv]
    · simp
  · intro x _ hxu
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hxu]
  · simp

private theorem swap_sum_2_2 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem swap_sum_2_3 {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ c, ∑ b, ∑ d, ∑ e, f a b c d e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, ∑ e, f a b c d e := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e :=
          Finset.sum_congr rfl fun c _ => swap_sum_2_2 (fun a b d e => f a b c d e)

private theorem trace_opC1_tensor3 (ρ O : Matrix J J ℂ) :
    (opC1 J * tensor3 ρ O O).trace = ∑ a : J, ρ a a * O a a * O a a := by
  rw [trace_op_tensor3]
  have hinner (x y : Fin 3 → J) :
      opC1 J x y * (ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)) =
        ∑ a : J, ((if x = ![a, a, a] then (1 : ℂ) else 0) * (if y = ![a, a, a] then 1 else 0)) *
          (ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)) := by
    simp only [opC1, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : x = ![a, a, a] <;> by_cases h2 : y = ![a, a, a] <;> simp [h1, h2]
  simp_rw [hinner]
  calc
    (∑ x : Fin 3 → J, ∑ y : Fin 3 → J, ∑ a : J,
        ((if x = ![a, a, a] then (1 : ℂ) else 0) * (if y = ![a, a, a] then 1 else 0)) *
          (ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)))
      = ∑ x : Fin 3 → J, ∑ a : J, ∑ y : Fin 3 → J,
        ((if x = ![a, a, a] then (1 : ℂ) else 0) * (if y = ![a, a, a] then 1 else 0)) *
          (ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : J, ∑ x : Fin 3 → J, ∑ y : Fin 3 → J,
        ((if x = ![a, a, a] then (1 : ℂ) else 0) * (if y = ![a, a, a] then 1 else 0)) *
          (ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)) := Finset.sum_comm
    _ = ∑ a : J, ρ a a * O a a * O a a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp

private theorem trace_opC2_tensor3 (ρ O : Matrix J J ℂ) :
    (opC2 J * tensor3 ρ O O).trace =
      (∑ a : J, ∑ b : J, ρ b b * O a a * O a a) +
      (∑ a : J, ∑ b : J, ρ b a * O a b * O a a) +
      (∑ a : J, ∑ b : J, ρ b a * O a a * O a b) +
      (∑ a : J, ∑ b : J, ρ a b * O b a * O a a) +
      (∑ a : J, ∑ b : J, ρ a a * O b b * O a a) +
      (∑ a : J, ∑ b : J, ρ a a * O b a * O a b) +
      (∑ a : J, ∑ b : J, ρ a b * O a a * O b a) +
      (∑ a : J, ∑ b : J, ρ a a * O a b * O b a) +
      (∑ a : J, ∑ b : J, ρ a a * O a a * O b b) := by
  rw [trace_op_tensor3]
  let f : (Fin 3 → J) → (Fin 3 → J) → ℂ := fun x y => ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)
  change (∑ x : Fin 3 → J, ∑ y : Fin 3 → J, opC2 J x y * f x y) = _
  simp only [opC2, Matrix.of_apply, Finset.sum_mul]
  rw [swap_sum_2_2]
  have hsplit (a b : J) :
      (∑ x : Fin 3 → J, ∑ y : Fin 3 → J,
        (((if x = ![b, a, a] then (1 : ℂ) else 0) +
            (if x = ![a, b, a] then 1 else 0) +
            (if x = ![a, a, b] then 1 else 0)) *
          ((if y = ![b, a, a] then (1 : ℂ) else 0) +
            (if y = ![a, b, a] then 1 else 0) +
            (if y = ![a, a, b] then 1 else 0))) * f x y) =
        f ![b, a, a] ![b, a, a] + f ![a, b, a] ![b, a, a] + f ![a, a, b] ![b, a, a] +
        f ![b, a, a] ![a, b, a] + f ![a, b, a] ![a, b, a] + f ![a, a, b] ![a, b, a] +
        f ![b, a, a] ![a, a, b] + f ![a, b, a] ![a, a, b] + f ![a, a, b] ![a, a, b] := by
    have hpoint (x y : Fin 3 → J) :
        (((if x = ![b, a, a] then (1 : ℂ) else 0) +
            (if x = ![a, b, a] then 1 else 0) +
            (if x = ![a, a, b] then 1 else 0)) *
          ((if y = ![b, a, a] then (1 : ℂ) else 0) +
            (if y = ![a, b, a] then 1 else 0) +
            (if y = ![a, a, b] then 1 else 0))) * f x y =
        ((if x = ![b, a, a] then (1 : ℂ) else 0) * (if y = ![b, a, a] then 1 else 0)) * f x y +
        ((if x = ![a, b, a] then (1 : ℂ) else 0) * (if y = ![b, a, a] then 1 else 0)) * f x y +
        ((if x = ![a, a, b] then (1 : ℂ) else 0) * (if y = ![b, a, a] then 1 else 0)) * f x y +
        ((if x = ![b, a, a] then (1 : ℂ) else 0) * (if y = ![a, b, a] then 1 else 0)) * f x y +
        ((if x = ![a, b, a] then (1 : ℂ) else 0) * (if y = ![a, b, a] then 1 else 0)) * f x y +
        ((if x = ![a, a, b] then (1 : ℂ) else 0) * (if y = ![a, b, a] then 1 else 0)) * f x y +
        ((if x = ![b, a, a] then (1 : ℂ) else 0) * (if y = ![a, a, b] then 1 else 0)) * f x y +
        ((if x = ![a, b, a] then (1 : ℂ) else 0) * (if y = ![a, a, b] then 1 else 0)) * f x y +
        ((if x = ![a, a, b] then (1 : ℂ) else 0) * (if y = ![a, a, b] then 1 else 0)) * f x y := by
      ring
    simp_rw [hpoint, Finset.sum_add_distrib, eval_sum_basis_term]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rfl

private theorem trace_opC3_tensor3 (ρ O : Matrix J J ℂ) :
    (opC3 J * tensor3 ρ O O).trace =
      (∑ a : J, ∑ b : J, ρ b b * O b a * O b a) +
      (∑ a : J, ∑ b : J, ρ b a * O b b * O b a) +
      (∑ a : J, ∑ b : J, ρ b a * O b a * O b b) +
      (∑ a : J, ∑ b : J, ρ b b * O a b * O a b) +
      (∑ a : J, ∑ b : J, ρ a b * O b b * O a b) +
      (∑ a : J, ∑ b : J, ρ a b * O a b * O b b) := by
  rw [trace_op_tensor3]
  let f : (Fin 3 → J) → (Fin 3 → J) → ℂ := fun x y => ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)
  change (∑ x : Fin 3 → J, ∑ y : Fin 3 → J, opC3 J x y * f x y) = _
  simp only [opC3, Matrix.of_apply, Finset.sum_mul]
  rw [swap_sum_2_2]
  have hsplit (a b : J) :
      (∑ x : Fin 3 → J, ∑ y : Fin 3 → J,
        ((((if x = ![b, a, a] then (1 : ℂ) else 0) +
              (if x = ![a, b, a] then 1 else 0) +
              (if x = ![a, a, b] then 1 else 0)) *
            (if y = ![b, b, b] then 1 else 0)) +
          ((if x = ![b, b, b] then (1 : ℂ) else 0) *
            ((if y = ![b, a, a] then (1 : ℂ) else 0) +
              (if y = ![a, b, a] then 1 else 0) +
              (if y = ![a, a, b] then 1 else 0)))) * f x y) =
        f ![b, a, a] ![b, b, b] + f ![a, b, a] ![b, b, b] + f ![a, a, b] ![b, b, b] +
        f ![b, b, b] ![b, a, a] + f ![b, b, b] ![a, b, a] + f ![b, b, b] ![a, a, b] := by
    have hpoint (x y : Fin 3 → J) :
        ((((if x = ![b, a, a] then (1 : ℂ) else 0) +
              (if x = ![a, b, a] then 1 else 0) +
              (if x = ![a, a, b] then 1 else 0)) *
            (if y = ![b, b, b] then 1 else 0)) +
          ((if x = ![b, b, b] then (1 : ℂ) else 0) *
            ((if y = ![b, a, a] then (1 : ℂ) else 0) +
              (if y = ![a, b, a] then 1 else 0) +
              (if y = ![a, a, b] then 1 else 0)))) * f x y =
        ((if x = ![b, a, a] then (1 : ℂ) else 0) * (if y = ![b, b, b] then 1 else 0)) * f x y +
        ((if x = ![a, b, a] then (1 : ℂ) else 0) * (if y = ![b, b, b] then 1 else 0)) * f x y +
        ((if x = ![a, a, b] then (1 : ℂ) else 0) * (if y = ![b, b, b] then 1 else 0)) * f x y +
        ((if x = ![b, b, b] then (1 : ℂ) else 0) * (if y = ![b, a, a] then 1 else 0)) * f x y +
        ((if x = ![b, b, b] then (1 : ℂ) else 0) * (if y = ![a, b, a] then 1 else 0)) * f x y +
        ((if x = ![b, b, b] then (1 : ℂ) else 0) * (if y = ![a, a, b] then 1 else 0)) * f x y := by
      ring
    simp_rw [hpoint, Finset.sum_add_distrib, eval_sum_basis_term]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rfl

private theorem trace_opC4_tensor3 (ρ O : Matrix J J ℂ) :
    (opC4 J * tensor3 ρ O O).trace =
      (∑ a : J, ∑ b : J, ∑ c : J, ρ a a * O b b * O c c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O a b * O b c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O c b * O a c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O a b * O c c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ a a * O c b * O b c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O b b * O a c) := by
  rw [trace_op_tensor3]
  let f : (Fin 3 → J) → (Fin 3 → J) → ℂ := fun x y => ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)
  change (∑ x : Fin 3 → J, ∑ y : Fin 3 → J, opC4 J x y * f x y) = _
  simp only [opC4, Matrix.of_apply, Finset.sum_mul]
  rw [swap_sum_2_3]
  have hsplit (a b c : J) :
      (∑ x : Fin 3 → J, ∑ y : Fin 3 → J,
        ((if x = ![a, b, c] then (1 : ℂ) else 0) *
          ((if y = ![a, b, c] then (1 : ℂ) else 0) +
            (if y = ![c, a, b] then 1 else 0) +
            (if y = ![b, c, a] then 1 else 0) +
            (if y = ![b, a, c] then 1 else 0) +
            (if y = ![a, c, b] then 1 else 0) +
            (if y = ![c, b, a] then 1 else 0))) * f x y) =
        f ![a, b, c] ![a, b, c] + f ![a, b, c] ![c, a, b] + f ![a, b, c] ![b, c, a] +
        f ![a, b, c] ![b, a, c] + f ![a, b, c] ![a, c, b] + f ![a, b, c] ![c, b, a] := by
    have hpoint (x y : Fin 3 → J) :
        ((if x = ![a, b, c] then (1 : ℂ) else 0) *
          ((if y = ![a, b, c] then (1 : ℂ) else 0) +
            (if y = ![c, a, b] then 1 else 0) +
            (if y = ![b, c, a] then 1 else 0) +
            (if y = ![b, a, c] then 1 else 0) +
            (if y = ![a, c, b] then 1 else 0) +
            (if y = ![c, b, a] then 1 else 0))) * f x y =
        ((if x = ![a, b, c] then (1 : ℂ) else 0) * (if y = ![a, b, c] then 1 else 0)) * f x y +
        ((if x = ![a, b, c] then (1 : ℂ) else 0) * (if y = ![c, a, b] then 1 else 0)) * f x y +
        ((if x = ![a, b, c] then (1 : ℂ) else 0) * (if y = ![b, c, a] then 1 else 0)) * f x y +
        ((if x = ![a, b, c] then (1 : ℂ) else 0) * (if y = ![b, a, c] then 1 else 0)) * f x y +
        ((if x = ![a, b, c] then (1 : ℂ) else 0) * (if y = ![a, c, b] then 1 else 0)) * f x y +
        ((if x = ![a, b, c] then (1 : ℂ) else 0) * (if y = ![c, b, a] then 1 else 0)) * f x y := by
      ring
    simp_rw [hpoint, Finset.sum_add_distrib, eval_sum_basis_term]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rfl

private theorem trace_opC5_tensor3 (ρ O : Matrix J J ℂ) :
    (opC5 J * tensor3 ρ O O).trace =
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O b a * O c c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O c a * O b c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O b a * O b c) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O b c * O c a) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O c c * O b a) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O b c * O b a) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b c * O b a * O c a) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ b c * O c a * O b a) +
      (∑ a : J, ∑ b : J, ∑ c : J, ρ c c * O b a * O b a) := by
  rw [trace_op_tensor3]
  let f : (Fin 3 → J) → (Fin 3 → J) → ℂ := fun x y => ρ (y 0) (x 0) * O (y 1) (x 1) * O (y 2) (x 2)
  change (∑ x : Fin 3 → J, ∑ y : Fin 3 → J, opC5 J x y * f x y) = _
  simp only [opC5, Matrix.of_apply, Finset.sum_mul]
  rw [swap_sum_2_3]
  have hsplit (a b c : J) :
      (∑ x : Fin 3 → J, ∑ y : Fin 3 → J,
        (((if x = ![a, a, c] then (1 : ℂ) else 0) +
            (if x = ![a, c, a] then 1 else 0) +
            (if x = ![c, a, a] then 1 else 0)) *
          ((if y = ![b, b, c] then (1 : ℂ) else 0) +
            (if y = ![b, c, b] then 1 else 0) +
            (if y = ![c, b, b] then 1 else 0))) * f x y) =
        f ![a, a, c] ![b, b, c] + f ![a, a, c] ![b, c, b] + f ![a, a, c] ![c, b, b] +
        f ![a, c, a] ![b, b, c] + f ![a, c, a] ![b, c, b] + f ![a, c, a] ![c, b, b] +
        f ![c, a, a] ![b, b, c] + f ![c, a, a] ![b, c, b] + f ![c, a, a] ![c, b, b] := by
    have hpoint (x y : Fin 3 → J) :
        (((if x = ![a, a, c] then (1 : ℂ) else 0) +
            (if x = ![a, c, a] then 1 else 0) +
            (if x = ![c, a, a] then 1 else 0)) *
          ((if y = ![b, b, c] then (1 : ℂ) else 0) +
            (if y = ![b, c, b] then 1 else 0) +
            (if y = ![c, b, b] then 1 else 0))) * f x y =
        ((if x = ![a, a, c] then (1 : ℂ) else 0) * (if y = ![b, b, c] then 1 else 0)) * f x y +
        ((if x = ![a, a, c] then (1 : ℂ) else 0) * (if y = ![b, c, b] then 1 else 0)) * f x y +
        ((if x = ![a, a, c] then (1 : ℂ) else 0) * (if y = ![c, b, b] then 1 else 0)) * f x y +
        ((if x = ![a, c, a] then (1 : ℂ) else 0) * (if y = ![b, b, c] then 1 else 0)) * f x y +
        ((if x = ![a, c, a] then (1 : ℂ) else 0) * (if y = ![b, c, b] then 1 else 0)) * f x y +
        ((if x = ![a, c, a] then (1 : ℂ) else 0) * (if y = ![c, b, b] then 1 else 0)) * f x y +
        ((if x = ![c, a, a] then (1 : ℂ) else 0) * (if y = ![b, b, c] then 1 else 0)) * f x y +
        ((if x = ![c, a, a] then (1 : ℂ) else 0) * (if y = ![b, c, b] then 1 else 0)) * f x y +
        ((if x = ![c, a, a] then (1 : ℂ) else 0) * (if y = ![c, b, b] then 1 else 0)) * f x y := by
      ring
    simp_rw [hpoint, Finset.sum_add_distrib, eval_sum_basis_term]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rfl

end ThreeCopyOperators

section SpectralContractionLemmas

variable {J : Type} [Fintype J] [DecidableEq J]

private theorem norm_sum_sq_le_weighted {α : Type} (s : Finset α) (p : α → ℝ) (z : α → ℂ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hsum : ∑ a ∈ s, p a = 1) :
    ‖∑ a ∈ s, (p a : ℂ) * z a‖ ^ 2 ≤ ∑ a ∈ s, p a * ‖z a‖ ^ 2 := by
  have h1 : ‖∑ a ∈ s, (p a : ℂ) * z a‖ ≤ ∑ a ∈ s, Real.sqrt (p a) * (Real.sqrt (p a) * ‖z a‖) := by
    calc
      ‖∑ a ∈ s, (p a : ℂ) * z a‖ ≤ ∑ a ∈ s, ‖(p a : ℂ) * z a‖ := norm_sum_le _ _
      _ = ∑ a ∈ s, p a * ‖z a‖ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp a ha)]
      _ = ∑ a ∈ s, Real.sqrt (p a) * (Real.sqrt (p a) * ‖z a‖) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hp a ha)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => Real.sqrt (p a))
    (fun a => Real.sqrt (p a) * ‖z a‖)
  have hsq1 : (∑ a ∈ s, Real.sqrt (p a) ^ 2) = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun a ha => Real.sq_sqrt (hp a ha)
  have hsq2 : (∑ a ∈ s, (Real.sqrt (p a) * ‖z a‖) ^ 2) = ∑ a ∈ s, p a * ‖z a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_pow, Real.sq_sqrt (hp a ha)]
  calc
    ‖∑ a ∈ s, (p a : ℂ) * z a‖ ^ 2
      ≤ (∑ a ∈ s, Real.sqrt (p a) * (Real.sqrt (p a) * ‖z a‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ a ∈ s, Real.sqrt (p a) ^ 2) * (∑ a ∈ s, (Real.sqrt (p a) * ‖z a‖) ^ 2) := hcs
    _ = ∑ a ∈ s, p a * ‖z a‖ ^ 2 := by rw [hsq1, hsq2, one_mul]

omit [DecidableEq J] in
private theorem hermitian_sq_trace_eq_normSq (O : Matrix J J ℂ) (hO : O.IsHermitian) :
    (O * O).trace.re = ∑ x : J, ∑ y : J, ‖O x y‖ ^ 2 := by
  have hO' : ∀ x y : J, O y x = (starRingEnd ℂ) (O x y) := fun x y => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hO y) x).symm
  have htr : (O * O).trace = ∑ x : J, ∑ y : J, ((‖O x y‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hO' x y, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [htr]
  simp only [Complex.re_sum, Complex.ofReal_re]

omit [DecidableEq J] in
private theorem frob_normSq_nonneg (O : Matrix J J ℂ) (hO : O.IsHermitian) :
    0 ≤ (O * O).trace.re := by
  rw [hermitian_sq_trace_eq_normSq O hO]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype J] [DecidableEq J] in
private theorem density_diag_nonneg (ρ : Matrix J J ℂ) (hρ : ρ.PosSemidef) (x : J) :
    0 ≤ (ρ x x).re := by
  have h := hρ.2 (Finsupp.single x 1)
  simp only [Finsupp.sum_single_index, zero_mul, mul_zero, star_zero, star_one, one_mul,
    mul_one] at h
  exact (Complex.le_def.mp h).1

omit [DecidableEq J] in
private theorem density_diag_sum (ρ : Matrix J J ℂ) (ht : ρ.trace = 1) :
    ∑ x : J, (ρ x x).re = 1 := by
  have h := congrArg Complex.re ht
  simpa [Matrix.trace, Matrix.diag_apply] using h

omit [DecidableEq J] in
private theorem density_diag_le_one (ρ : Matrix J J ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (x : J) : (ρ x x).re ≤ 1 := by
  rw [← density_diag_sum ρ ht]
  exact Finset.single_le_sum (fun y _ => density_diag_nonneg ρ hρ y) (mem_univ x)

omit [Fintype J] [DecidableEq J] in
private theorem density_diag_eq_re (ρ : Matrix J J ℂ) (hρ : ρ.PosSemidef) (x : J) :
    ρ x x = ((ρ x x).re : ℂ) := by
  have him : (ρ x x).im = 0 := by
    have h := congrFun (congrFun hρ.isHermitian x) x
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  exact Complex.ext rfl (by simp [him])

omit [Fintype J] [DecidableEq J] in
private theorem hermitian_diag_eq_re (O : Matrix J J ℂ) (hO : O.IsHermitian) (x : J) :
    O x x = ((O x x).re : ℂ) := by
  have him : (O x x).im = 0 := by
    have h := congrFun (congrFun hO x) x
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  exact Complex.ext rfl (by simp [him])

private theorem density_mul_trace_norm_le (ρ M N : Matrix J J ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ‖(ρ * (M * N)).trace‖ ≤
      ((∑ x : J, ∑ y : J, ‖M x y‖ ^ 2) + (∑ x : J, ∑ y : J, ‖N x y‖ ^ 2)) / 2 := by
  let hH := hρ.isHermitian
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  let D : Matrix J J ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU' : U * star U = 1 := by simp [U]
  have hρ_eq : ρ = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have htr_eig : (∑ i : J, hH.eigenvalues i) = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [ht] at h
    have hre := congrArg Complex.re h
    simpa [Complex.ofReal_sum] using hre.symm
  have hnn : ∀ i : J, 0 ≤ hH.eigenvalues i := hρ.eigenvalues_nonneg
  have hle1 : ∀ i : J, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← htr_eig]
    exact Finset.single_le_sum (fun j _ => hnn j) (mem_univ i)
  let A : Matrix J J ℂ := star U * M
  let B : Matrix J J ℂ := N * U
  have htr_eq : (ρ * (M * N)).trace = ∑ i : J, (hH.eigenvalues i : ℂ) * (A * B) i i := by
    have h1 : (ρ * (M * N)).trace = (D * (A * B)).trace := by
      rw [hρ_eq]
      calc
        (U * D * star U * (M * N)).trace
          = (U * (D * star U * (M * N))).trace := by simp only [Matrix.mul_assoc]
        _ = (D * star U * (M * N) * U).trace := Matrix.trace_mul_comm _ _
        _ = (D * (A * B)).trace := by simp only [A, B, Matrix.mul_assoc]
    rw [h1]
    simp [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have hnorm_row (i : J) :
      ‖(A * B) i i‖ ≤ ((∑ j : J, ‖A i j‖ ^ 2) + (∑ j : J, ‖B j i‖ ^ 2)) / 2 := by
    rw [Matrix.mul_apply]
    calc
      ‖∑ j : J, A i j * B j i‖ ≤ ∑ j : J, ‖A i j * B j i‖ := norm_sum_le _ _
      _ = ∑ j : J, ‖A i j‖ * ‖B j i‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j : J, (‖A i j‖ ^ 2 + ‖B j i‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          nlinarith [sq_nonneg (‖A i j‖ - ‖B j i‖)]
      _ = ((∑ j : J, ‖A i j‖ ^ 2) + (∑ j : J, ‖B j i‖ ^ 2)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hfrobA : (∑ i : J, ∑ j : J, ‖A i j‖ ^ 2) = ∑ x : J, ∑ y : J, ‖M x y‖ ^ 2 := by
    have htrA : (A * Aᴴ).trace = (M * Mᴴ).trace := by
      calc
        (A * Aᴴ).trace = (star U * (M * Mᴴ) * U).trace := by
            simp only [A, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (U * (star U * (M * Mᴴ))).trace := Matrix.trace_mul_comm _ _
        _ = (U * star U * (M * Mᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (M * Mᴴ).trace := by rw [hU', Matrix.one_mul]
    have hre1 : (A * Aᴴ).trace.re = ∑ i : J, ∑ j : J, ‖A i j‖ ^ 2 := by
      have : (A * Aᴴ).trace = ∑ i : J, ∑ j : J, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [this]; simp only [Complex.re_sum, Complex.ofReal_re]
    have hre2 : (M * Mᴴ).trace.re = ∑ x : J, ∑ y : J, ‖M x y‖ ^ 2 := by
      have : (M * Mᴴ).trace = ∑ x : J, ∑ y : J, ((‖M x y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [this]; simp only [Complex.re_sum, Complex.ofReal_re]
    rw [← hre1, htrA, hre2]
  have hfrobB : (∑ i : J, ∑ j : J, ‖B j i‖ ^ 2) = ∑ x : J, ∑ y : J, ‖N x y‖ ^ 2 := by
    have htrB : (Bᴴ * B).trace = (Nᴴ * N).trace := by
      calc
        (Bᴴ * B).trace = (star U * (Nᴴ * N) * U).trace := by
            simp only [B, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        _ = (U * (star U * (Nᴴ * N))).trace := Matrix.trace_mul_comm _ _
        _ = (U * star U * (Nᴴ * N)).trace := by simp only [Matrix.mul_assoc]
        _ = (Nᴴ * N).trace := by rw [hU', Matrix.one_mul]
    have hre1 : (Bᴴ * B).trace.re = ∑ i : J, ∑ j : J, ‖B j i‖ ^ 2 := by
      have : (Bᴴ * B).trace = ∑ i : J, ∑ j : J, ((‖B j i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [this]; simp only [Complex.re_sum, Complex.ofReal_re]
    have hre2 : (Nᴴ * N).trace.re = ∑ x : J, ∑ y : J, ‖N x y‖ ^ 2 := by
      have : (Nᴴ * N).trace = ∑ y : J, ∑ x : J, ((‖N x y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [this, Finset.sum_comm]; simp only [Complex.re_sum, Complex.ofReal_re]
    rw [← hre1, htrB, hre2]
  rw [htr_eq]
  calc
    ‖∑ i : J, (hH.eigenvalues i : ℂ) * (A * B) i i‖
      ≤ ∑ i : J, ‖(hH.eigenvalues i : ℂ) * (A * B) i i‖ := norm_sum_le _ _
    _ = ∑ i : J, hH.eigenvalues i * ‖(A * B) i i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn i)]
    _ ≤ ∑ i : J, 1 * ‖(A * B) i i‖ := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hle1 i) (norm_nonneg _)
    _ = ∑ i : J, ‖(A * B) i i‖ := by simp
    _ ≤ ∑ i : J, ((∑ j : J, ‖A i j‖ ^ 2) + (∑ j : J, ‖B j i‖ ^ 2)) / 2 :=
        Finset.sum_le_sum fun i _ => hnorm_row i
    _ = ((∑ i : J, ∑ j : J, ‖A i j‖ ^ 2) + (∑ i : J, ∑ j : J, ‖B j i‖ ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ((∑ x : J, ∑ y : J, ‖M x y‖ ^ 2) + (∑ x : J, ∑ y : J, ‖N x y‖ ^ 2)) / 2 := by
        rw [hfrobA, hfrobB]

/-- Appendix E.2, Eq. (E34) core lemma: for any density matrix `ρ`, arbitrary matrix `M` with
`‖M‖_F² = tr(O²)`, and Hermitian `O`, `‖∑_y (ρ * M) y y * O y y‖ ≤ tr(O²)`. -/
private theorem density_diag_weighted_norm_le (ρ M O : Matrix J J ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian)
    (hMfrob : ∑ x : J, ∑ y : J, ‖M x y‖ ^ 2 = (O * O).trace.re) :
    ‖∑ y : J, (ρ * M) y y * O y y‖ ≤ (O * O).trace.re := by
  let hH := hρ.isHermitian
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  let D : Matrix J J ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU : star U * U = 1 := by simp [U]
  have hU' : U * star U = 1 := by simp [U]
  have hρ_eq : ρ = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have htr_eig : (∑ i : J, hH.eigenvalues i) = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [ht] at h
    have hre := congrArg Complex.re h
    simpa [Complex.ofReal_sum] using hre.symm
  have hnn : ∀ i : J, 0 ≤ hH.eigenvalues i := hρ.eigenvalues_nonneg
  have hle1 : ∀ i : J, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← htr_eig]
    exact Finset.single_le_sum (fun j _ => hnn j) (mem_univ i)
  let A : Matrix J J ℂ := star U * M
  have hdiag (y : J) : (ρ * M) y y = ∑ i : J, (hH.eigenvalues i : ℂ) * (U y i * A i y) := by
    have hmul : ρ * M = U * (D * A) := by
      rw [hρ_eq]; simp only [A, Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D, Matrix.diagonal_mul, Function.comp_apply]
    change U y i * ((hH.eigenvalues i : ℂ) * A i y) = (hH.eigenvalues i : ℂ) * (U y i * A i y)
    ring
  have hUcol_le (y i : J) : ‖U y i‖ ^ 2 ≤ 1 := by
    have hcol : (∑ z : J, ‖U z i‖ ^ 2) = 1 := by
      have h1 := congrFun (congrFun hU i) i
      simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply_eq,
        Complex.conj_mul', ← Complex.ofReal_pow] at h1
      have hre := congrArg Complex.re h1
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre
    rw [← hcol]
    exact Finset.single_le_sum (f := fun z => ‖U z i‖ ^ 2) (fun z _ => sq_nonneg _) (mem_univ y)
  have hfrobA : (∑ i : J, ∑ y : J, ‖A i y‖ ^ 2) = (O * O).trace.re := by
    have htrA : (A * Aᴴ).trace = (M * Mᴴ).trace := by
      calc
        (A * Aᴴ).trace = (star U * (M * Mᴴ) * U).trace := by
            simp only [A, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (U * (star U * (M * Mᴴ))).trace := Matrix.trace_mul_comm _ _
        _ = (U * star U * (M * Mᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (M * Mᴴ).trace := by rw [hU', Matrix.one_mul]
    have hre1 : (A * Aᴴ).trace.re = ∑ i : J, ∑ y : J, ‖A i y‖ ^ 2 := by
      have : (A * Aᴴ).trace = ∑ i : J, ∑ y : J, ((‖A i y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [this]; simp only [Complex.re_sum, Complex.ofReal_re]
    have hre2 : (M * Mᴴ).trace.re = ∑ x : J, ∑ y : J, ‖M x y‖ ^ 2 := by
      have : (M * Mᴴ).trace = ∑ x : J, ∑ y : J, ((‖M x y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [this]; simp only [Complex.re_sum, Complex.ofReal_re]
    rw [← hre1, htrA, hre2, hMfrob]
  have hsum_a : ∑ y : J, ‖(ρ * M) y y‖ ^ 2 ≤ (O * O).trace.re := by
    calc
      ∑ y : J, ‖(ρ * M) y y‖ ^ 2
        = ∑ y : J, ‖∑ i : J, (hH.eigenvalues i : ℂ) * (U y i * A i y)‖ ^ 2 :=
            Finset.sum_congr rfl fun y _ => by rw [hdiag y]
      _ ≤ ∑ y : J, ∑ i : J, hH.eigenvalues i * ‖U y i * A i y‖ ^ 2 :=
            Finset.sum_le_sum fun y _ =>
              norm_sum_sq_le_weighted univ hH.eigenvalues (fun i => U y i * A i y)
                (fun i _ => hnn i) htr_eig
      _ ≤ ∑ y : J, ∑ i : J, 1 * (1 * ‖A i y‖ ^ 2) := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, mul_pow]
            exact mul_le_mul (hle1 i)
              (mul_le_mul_of_nonneg_right (hUcol_le y i) (sq_nonneg _))
              (by positivity) zero_le_one
      _ = ∑ i : J, ∑ y : J, ‖A i y‖ ^ 2 := by
            simp only [one_mul]
            exact Finset.sum_comm
      _ = (O * O).trace.re := hfrobA
  have hsum_b : ∑ y : J, ‖O y y‖ ^ 2 ≤ (O * O).trace.re := by
    rw [hermitian_sq_trace_eq_normSq O hO]
    exact Finset.sum_le_sum fun y _ =>
      Finset.single_le_sum (f := fun z => ‖O y z‖ ^ 2) (fun z _ => sq_nonneg _) (mem_univ y)
  have hE : 0 ≤ (O * O).trace.re := frob_normSq_nonneg O hO
  have hsq : ‖∑ y : J, (ρ * M) y y * O y y‖ ^ 2 ≤ (O * O).trace.re ^ 2 := by
    have htri : ‖∑ y : J, (ρ * M) y y * O y y‖ ≤ ∑ y : J, ‖(ρ * M) y y‖ * ‖O y y‖ := by
      calc
        ‖∑ y : J, (ρ * M) y y * O y y‖ ≤ ∑ y : J, ‖(ρ * M) y y * O y y‖ := norm_sum_le _ _
        _ = ∑ y : J, ‖(ρ * M) y y‖ * ‖O y y‖ :=
            Finset.sum_congr rfl fun y _ => norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun y : J => ‖(ρ * M) y y‖)
      (fun y : J => ‖O y y‖)
    calc
      ‖∑ y : J, (ρ * M) y y * O y y‖ ^ 2
        ≤ (∑ y : J, ‖(ρ * M) y y‖ * ‖O y y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ y : J, ‖(ρ * M) y y‖ ^ 2) * (∑ y : J, ‖O y y‖ ^ 2) := hcs
      _ ≤ (O * O).trace.re * (O * O).trace.re :=
          mul_le_mul hsum_a hsum_b (Finset.sum_nonneg fun _ _ => sq_nonneg _) hE
      _ = (O * O).trace.re ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (∑ y : J, (ρ * M) y y * O y y), hE, hsq]

omit [DecidableEq J] in
private theorem norm_transpose_frob (O : Matrix J J ℂ) (hO : O.IsHermitian) :
    ∑ x : J, ∑ y : J, ‖Oᵀ x y‖ ^ 2 = (O * O).trace.re := by
  rw [hermitian_sq_trace_eq_normSq O hO, Finset.sum_comm]
  rfl

omit [DecidableEq J] in
private theorem norm_diag_weighted_Osq_le (ρ O : Matrix J J ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian) :
    ‖∑ x : J, ∑ y : J, ρ x x * O x y * O y x‖ ≤ (O * O).trace.re := by
  have hO' : ∀ x y : J, O y x = (starRingEnd ℂ) (O x y) := fun x y => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hO y) x).symm
  have hrew : (∑ x : J, ∑ y : J, ρ x x * O x y * O y x) =
      ((∑ x : J, ∑ y : J, (ρ x x).re * ‖O x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_lhs => rw [density_diag_eq_re ρ hρ x]
    rw [hO' x y, mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hrew, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (density_diag_nonneg ρ hρ x) (sq_nonneg _)),
    hermitian_sq_trace_eq_normSq O hO]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hle := density_diag_le_one ρ hρ ht x
  nlinarith [sq_nonneg ‖O x y‖]

omit [DecidableEq J] in
private theorem norm_diag_weighted_Osq_no_conj_le (ρ O : Matrix J J ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian) :
    ‖∑ a : J, ∑ b : J, ρ b b * O b a * O b a‖ ≤ (O * O).trace.re := by
  calc
    ‖∑ a : J, ∑ b : J, ρ b b * O b a * O b a‖
      ≤ ∑ a : J, ∑ b : J, ‖ρ b b * O b a * O b a‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = ∑ b : J, ∑ a : J, (ρ b b).re * ‖O b a‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul, norm_mul]
        conv_lhs => rw [density_diag_eq_re ρ hρ b]
        rw [Complex.norm_real, Real.norm_of_nonneg (density_diag_nonneg ρ hρ b), mul_assoc, pow_two]
    _ ≤ ∑ b : J, ∑ a : J, ‖O b a‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_
        have hle := density_diag_le_one ρ hρ ht b
        nlinarith [sq_nonneg ‖O b a‖]
    _ = (O * O).trace.re := (hermitian_sq_trace_eq_normSq O hO).symm

omit [DecidableEq J] in
/-- Appendix B, Lemma 3 Eq. (B12): `‖tr(C⁽ⁱ⁾ (ρ ⊗ O₀ ⊗ O₀))‖ ≤ tr(O₀²)`. -/
theorem lemma3_bound_C1 (ρ O : Matrix J J ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hO : O.IsHermitian) :
    ‖(opC1 J * tensor3 ρ O O).trace‖ ≤ (O * O).trace.re := by
  rw [trace_opC1_tensor3]
  calc
    ‖∑ a : J, ρ a a * O a a * O a a‖
      ≤ ∑ a : J, ‖ρ a a * O a a * O a a‖ := norm_sum_le _ _
    _ = ∑ a : J, (ρ a a).re * ‖O a a‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul, norm_mul]
        conv_lhs => rw [density_diag_eq_re ρ hρ a]
        rw [Complex.norm_real, Real.norm_of_nonneg (density_diag_nonneg ρ hρ a), mul_assoc, pow_two]
    _ ≤ ∑ a : J, ‖O a a‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hle := density_diag_le_one ρ hρ ht a
        nlinarith [sq_nonneg ‖O a a‖]
    _ ≤ ∑ a : J, ∑ b : J, ‖O a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun b => ‖O a b‖ ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
    _ = (O * O).trace.re := (hermitian_sq_trace_eq_normSq O hO).symm

/-- Appendix B, Lemma 3 Eq. (B13): `‖tr(C⁽ⁱⁱ⁾ (ρ ⊗ O₀ ⊗ O₀))‖ ≤ 7 tr(O₀²)`. -/
theorem lemma3_bound_C2 (ρ O : Matrix J J ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hO : O.IsHermitian) (hz : O.trace = 0) :
    ‖(opC2 J * tensor3 ρ O O).trace‖ ≤ 7 * (O * O).trace.re := by
  have hexpand := trace_opC2_tensor3 ρ O
  have htrO : (∑ b : J, O b b) = 0 := by simpa [Matrix.trace, Matrix.diag_apply] using hz
  have hzero5 : (∑ a : J, ∑ b : J, ρ a a * O b b * O a a) = 0 := by
    have hfact : (∑ a : J, ∑ b : J, ρ a a * O b b * O a a) =
        (∑ a : J, ρ a a * O a a) * (∑ b : J, O b b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfact, htrO, mul_zero]
  have hzero9 : (∑ a : J, ∑ b : J, ρ a a * O a a * O b b) = 0 := by
    have hfact : (∑ a : J, ∑ b : J, ρ a a * O a a * O b b) =
        (∑ a : J, ρ a a * O a a) * (∑ b : J, O b b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [hfact, htrO, mul_zero]
  have h1 : ‖∑ a : J, ∑ b : J, ρ b b * O a a * O a a‖ ≤ (O * O).trace.re := by
    have hfact : (∑ a : J, ∑ b : J, ρ b b * O a a * O a a) =
        ρ.trace * ∑ a : J, O a a * O a a := by
      rw [Matrix.trace, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp only [Matrix.diag_apply]; ring
    rw [hfact, ht, one_mul]
    calc
      ‖∑ a : J, O a a * O a a‖ ≤ ∑ a : J, ‖O a a * O a a‖ := norm_sum_le _ _
      _ = ∑ a : J, ‖O a a‖ ^ 2 := Finset.sum_congr rfl fun a _ => by rw [norm_mul, pow_two]
      _ ≤ ∑ a : J, ∑ b : J, ‖O a b‖ ^ 2 :=
          Finset.sum_le_sum fun a _ =>
            Finset.single_le_sum (f := fun b => ‖O a b‖ ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
      _ = (O * O).trace.re := (hermitian_sq_trace_eq_normSq O hO).symm
  have h4 : ‖∑ a : J, ∑ b : J, ρ a b * O b a * O a a‖ ≤ (O * O).trace.re := by
    have hrew : (∑ a : J, ∑ b : J, ρ a b * O b a * O a a) = ∑ a : J, (ρ * O) a a * O a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    rw [hrew]
    exact density_diag_weighted_norm_le ρ O O hρ ht hO (hermitian_sq_trace_eq_normSq O hO).symm
  have h2 : ‖∑ a : J, ∑ b : J, ρ b a * O a b * O a a‖ ≤ (O * O).trace.re := by
    have hconj : (∑ a : J, ∑ b : J, ρ b a * O a b * O a a) =
        (starRingEnd ℂ) (∑ a : J, ∑ b : J, ρ a b * O b a * O a a) := by
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hρab : (starRingEnd ℂ) (ρ a b) = ρ b a := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ.isHermitian b) a
      have hOba : (starRingEnd ℂ) (O b a) = O a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hO a) b
      have hOaa : (starRingEnd ℂ) (O a a) = O a a := by
        rw [hermitian_diag_eq_re O hO a, Complex.conj_ofReal]
      rw [hρab, hOba, hOaa]
    rw [hconj, RCLike.norm_conj]
    exact h4
  have h3 : ‖∑ a : J, ∑ b : J, ρ b a * O a a * O a b‖ ≤ (O * O).trace.re := by
    have hsame : (∑ a : J, ∑ b : J, ρ b a * O a a * O a b) =
        ∑ a : J, ∑ b : J, ρ b a * O a b * O a a :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsame]; exact h2
  have h7 : ‖∑ a : J, ∑ b : J, ρ a b * O a a * O b a‖ ≤ (O * O).trace.re := by
    have hsame : (∑ a : J, ∑ b : J, ρ a b * O a a * O b a) =
        ∑ a : J, ∑ b : J, ρ a b * O b a * O a a :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsame]; exact h4
  have h8 : ‖∑ a : J, ∑ b : J, ρ a a * O a b * O b a‖ ≤ (O * O).trace.re :=
    norm_diag_weighted_Osq_le ρ O hρ ht hO
  have h6 : ‖∑ a : J, ∑ b : J, ρ a a * O b a * O a b‖ ≤ (O * O).trace.re := by
    have hsame : (∑ a : J, ∑ b : J, ρ a a * O b a * O a b) =
        ∑ a : J, ∑ b : J, ρ a a * O a b * O b a :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsame]; exact h8
  rw [hexpand, hzero5, hzero9]
  have htri :
      ‖(∑ a, ∑ b, ρ b b * O a a * O a a) + (∑ a, ∑ b, ρ b a * O a b * O a a) +
        (∑ a, ∑ b, ρ b a * O a a * O a b) + (∑ a, ∑ b, ρ a b * O b a * O a a) + 0 +
        (∑ a, ∑ b, ρ a a * O b a * O a b) + (∑ a, ∑ b, ρ a b * O a a * O b a) +
        (∑ a, ∑ b, ρ a a * O a b * O b a) + 0‖ ≤
      ‖∑ a, ∑ b, ρ b b * O a a * O a a‖ + ‖∑ a, ∑ b, ρ b a * O a b * O a a‖ +
        ‖∑ a, ∑ b, ρ b a * O a a * O a b‖ + ‖∑ a, ∑ b, ρ a b * O b a * O a a‖ +
        ‖∑ a, ∑ b, ρ a a * O b a * O a b‖ + ‖∑ a, ∑ b, ρ a b * O a a * O b a‖ +
        ‖∑ a, ∑ b, ρ a a * O a b * O b a‖ := by
    simp only [add_zero]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl))
      le_rfl)) le_rfl)
  linarith

/-- Appendix B, Lemma 3 Eq. (B14): `‖tr(C⁽ⁱⁱⁱ⁾ (ρ ⊗ O₀ ⊗ O₀))‖ ≤ 6 tr(O₀²)`. -/
theorem lemma3_bound_C3 (ρ O : Matrix J J ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hO : O.IsHermitian) :
    ‖(opC3 J * tensor3 ρ O O).trace‖ ≤ 6 * (O * O).trace.re := by
  have hexpand := trace_opC3_tensor3 ρ O
  have h1 : ‖∑ a : J, ∑ b : J, ρ b b * O b a * O b a‖ ≤ (O * O).trace.re :=
    norm_diag_weighted_Osq_no_conj_le ρ O hρ ht hO
  have h4 : ‖∑ a : J, ∑ b : J, ρ b b * O a b * O a b‖ ≤ (O * O).trace.re := by
    have hconj : (∑ a : J, ∑ b : J, ρ b b * O a b * O a b) =
        (starRingEnd ℂ) (∑ a : J, ∑ b : J, ρ b b * O b a * O b a) := by
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hρbb : (starRingEnd ℂ) (ρ b b) = ρ b b := by
        rw [density_diag_eq_re ρ hρ b, Complex.conj_ofReal]
      have hOba : (starRingEnd ℂ) (O b a) = O a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hO a) b
      rw [hρbb, hOba]
    rw [hconj, RCLike.norm_conj]
    exact h1
  have h3 : ‖∑ a : J, ∑ b : J, ρ b a * O b a * O b b‖ ≤ (O * O).trace.re := by
    have hrew : (∑ a : J, ∑ b : J, ρ b a * O b a * O b b) = ∑ b : J, (ρ * Oᵀ) b b * O b b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    rw [hrew]
    exact density_diag_weighted_norm_le ρ Oᵀ O hρ ht hO (norm_transpose_frob O hO)
  have h2 : ‖∑ a : J, ∑ b : J, ρ b a * O b b * O b a‖ ≤ (O * O).trace.re := by
    have hsame : (∑ a : J, ∑ b : J, ρ b a * O b b * O b a) =
        ∑ a : J, ∑ b : J, ρ b a * O b a * O b b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsame]; exact h3
  have h6 : ‖∑ a : J, ∑ b : J, ρ a b * O a b * O b b‖ ≤ (O * O).trace.re := by
    have hconj : (∑ a : J, ∑ b : J, ρ a b * O a b * O b b) =
        (starRingEnd ℂ) (∑ a : J, ∑ b : J, ρ b a * O b a * O b b) := by
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hρba : (starRingEnd ℂ) (ρ b a) = ρ a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ.isHermitian a) b
      have hOba : (starRingEnd ℂ) (O b a) = O a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hO a) b
      have hObb : (starRingEnd ℂ) (O b b) = O b b := by
        rw [hermitian_diag_eq_re O hO b, Complex.conj_ofReal]
      rw [hρba, hOba, hObb]
    rw [hconj, RCLike.norm_conj]
    exact h3
  have h5 : ‖∑ a : J, ∑ b : J, ρ a b * O b b * O a b‖ ≤ (O * O).trace.re := by
    have hsame : (∑ a : J, ∑ b : J, ρ a b * O b b * O a b) =
        ∑ a : J, ∑ b : J, ρ a b * O a b * O b b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsame]; exact h6
  rw [hexpand]
  have htri :
      ‖(∑ a, ∑ b, ρ b b * O b a * O b a) + (∑ a, ∑ b, ρ b a * O b b * O b a) +
        (∑ a, ∑ b, ρ b a * O b a * O b b) + (∑ a, ∑ b, ρ b b * O a b * O a b) +
        (∑ a, ∑ b, ρ a b * O b b * O a b) + (∑ a, ∑ b, ρ a b * O a b * O b b)‖ ≤
      ‖∑ a, ∑ b, ρ b b * O b a * O b a‖ + ‖∑ a, ∑ b, ρ b a * O b b * O b a‖ +
        ‖∑ a, ∑ b, ρ b a * O b a * O b b‖ + ‖∑ a, ∑ b, ρ b b * O a b * O a b‖ +
        ‖∑ a, ∑ b, ρ a b * O b b * O a b‖ + ‖∑ a, ∑ b, ρ a b * O a b * O b b‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  linarith

/-- Appendix B, Lemma 3 Eq. (B15): `‖tr(C⁽ⁱᵛ⁾ (ρ ⊗ O₀ ⊗ O₀))‖ ≤ 3 tr(O₀²)`. -/
theorem lemma3_bound_C4 (ρ O : Matrix J J ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hO : O.IsHermitian) (hz : O.trace = 0) :
    ‖(opC4 J * tensor3 ρ O O).trace‖ ≤ 3 * (O * O).trace.re := by
  have hexpand := trace_opC4_tensor3 ρ O
  have htrO : (∑ c : J, O c c) = 0 := by simpa [Matrix.trace, Matrix.diag_apply] using hz
  have hzero1 : (∑ a : J, ∑ b : J, ∑ c : J, ρ a a * O b b * O c c) = 0 := by
    have : ∀ a b : J, (∑ c : J, ρ a a * O b b * O c c) = 0 := fun a b => by
      rw [← Finset.mul_sum, htrO, mul_zero]
    simp [this]
  have hzero4 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O a b * O c c) = 0 := by
    have : ∀ a b : J, (∑ c : J, ρ b a * O a b * O c c) = 0 := fun a b => by
      rw [← Finset.mul_sum, htrO, mul_zero]
    simp [this]
  have hzero6 : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O b b * O a c) = 0 := by
    have : ∀ a c : J, (∑ b : J, ρ c a * O b b * O a c) = 0 := fun a c => by
      have : (∑ b : J, ρ c a * O b b * O a c) = (ρ c a * O a c) * (∑ b : J, O b b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [this, htrO, mul_zero]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    simp [this]
  have h2_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O a b * O b c) = (ρ * (O * O)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h3_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O c b * O a c) = (ρ * (O * O)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have h5_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ a a * O c b * O b c) = (O * O).trace := by
    have hfact : (∑ a : J, ∑ b : J, ∑ c : J, ρ a a * O c b * O b c) =
        ρ.trace * (O * O).trace := by
      rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hfact, ht, one_mul]
  have htr_OO : ‖(ρ * (O * O)).trace‖ ≤ (O * O).trace.re := by
    have h := density_mul_trace_norm_le ρ O O hρ ht
    rw [← hermitian_sq_trace_eq_normSq O hO] at h
    linarith
  have hnorm_OO : ‖(O * O).trace‖ ≤ (O * O).trace.re := by
    have hre : (O * O).trace = ((O * O).trace.re : ℂ) := by
      rw [hermitian_sq_trace_eq_normSq O hO]
      have hO' : ∀ x y : J, O y x = (starRingEnd ℂ) (O x y) := fun x y => by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hO y) x).symm
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hO' x y, Complex.mul_conj', Complex.ofReal_pow]
    conv_lhs => rw [hre]
    rw [Complex.norm_real, Real.norm_of_nonneg (frob_normSq_nonneg O hO)]
  rw [hexpand, hzero1, hzero4, hzero6, h2_eq, h3_eq, h5_eq]
  have htri :
      ‖0 + (ρ * (O * O)).trace + (ρ * (O * O)).trace + 0 + (O * O).trace + 0‖ ≤
        ‖(ρ * (O * O)).trace‖ + ‖(ρ * (O * O)).trace‖ + ‖(O * O).trace‖ := by
    simp only [zero_add, add_zero]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Appendix B, Lemma 3 Eq. (B16): `‖tr(C⁽ᵛ⁾ (ρ ⊗ O₀ ⊗ O₀))‖ ≤ 7 tr(O₀²)`. -/
theorem lemma3_bound_C5 (ρ O : Matrix J J ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hO : O.IsHermitian) (hz : O.trace = 0) :
    ‖(opC5 J * tensor3 ρ O O).trace‖ ≤ 7 * (O * O).trace.re := by
  have hexpand := trace_opC5_tensor3 ρ O
  have htrO : (∑ c : J, O c c) = 0 := by simpa [Matrix.trace, Matrix.diag_apply] using hz
  have hzero1 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O b a * O c c) = 0 := by
    have : ∀ a b : J, (∑ c : J, ρ b a * O b a * O c c) = 0 := fun a b => by
      rw [← Finset.mul_sum, htrO, mul_zero]
    simp [this]
  have hzero5 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O c c * O b a) = 0 := by
    have : ∀ a b : J, (∑ c : J, ρ b a * O c c * O b a) = 0 := fun a b => by
      have : (∑ c : J, ρ b a * O c c * O b a) = (ρ b a * O b a) * (∑ c : J, O c c) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [this, htrO, mul_zero]
    simp [this]
  have h2_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O c a * O b c) = (ρ * (Oᵀ * Oᵀ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have h4_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * O b c * O c a) = (ρ * (Oᵀ * Oᵀ)).trace := by
    rw [← h2_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have h3_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O b a * O b c) = (ρ * (Oᵀ * O)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h6_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * O b c * O b a) = (ρ * (Oᵀ * O)).trace := by
    rw [← h3_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have h7_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ b c * O b a * O c a) = (ρ * (O * Oᵀ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  have h8_eq : (∑ a : J, ∑ b : J, ∑ c : J, ρ b c * O c a * O b a) = (ρ * (O * Oᵀ)).trace := by
    rw [← h7_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hb_TT : ‖(ρ * (Oᵀ * Oᵀ)).trace‖ ≤ (O * O).trace.re := by
    have h := density_mul_trace_norm_le ρ Oᵀ Oᵀ hρ ht
    rw [norm_transpose_frob O hO] at h
    linarith
  have hb_TO : ‖(ρ * (Oᵀ * O)).trace‖ ≤ (O * O).trace.re := by
    have h := density_mul_trace_norm_le ρ Oᵀ O hρ ht
    rw [norm_transpose_frob O hO, ← hermitian_sq_trace_eq_normSq O hO] at h
    linarith
  have hb_OT : ‖(ρ * (O * Oᵀ)).trace‖ ≤ (O * O).trace.re := by
    have h := density_mul_trace_norm_le ρ O Oᵀ hρ ht
    rw [norm_transpose_frob O hO, ← hermitian_sq_trace_eq_normSq O hO] at h
    linarith
  have hb_9 : ‖∑ a : J, ∑ b : J, ∑ c : J, ρ c c * O b a * O b a‖ ≤ (O * O).trace.re := by
    have hfact : (∑ a : J, ∑ b : J, ∑ c : J, ρ c c * O b a * O b a) =
        ρ.trace * (∑ a : J, ∑ b : J, O b a * O b a) := by
      rw [Matrix.trace, Finset.sum_mul]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp only [Matrix.diag_apply]; ring
    rw [hfact, ht, one_mul]
    calc
      ‖∑ a : J, ∑ b : J, O b a * O b a‖
        ≤ ∑ a : J, ∑ b : J, ‖O b a * O b a‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = ∑ b : J, ∑ a : J, ‖O b a‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
            rw [norm_mul, pow_two]
      _ = (O * O).trace.re := (hermitian_sq_trace_eq_normSq O hO).symm
  rw [hexpand, hzero1, hzero5, h2_eq, h4_eq, h3_eq, h6_eq, h7_eq, h8_eq]
  have htri :
      ‖0 + (ρ * (Oᵀ * Oᵀ)).trace + (ρ * (Oᵀ * O)).trace + (ρ * (Oᵀ * Oᵀ)).trace + 0 +
        (ρ * (Oᵀ * O)).trace + (ρ * (O * Oᵀ)).trace + (ρ * (O * Oᵀ)).trace +
        (∑ a, ∑ b, ∑ c, ρ c c * O b a * O b a)‖ ≤
      ‖(ρ * (Oᵀ * Oᵀ)).trace‖ + ‖(ρ * (Oᵀ * O)).trace‖ + ‖(ρ * (Oᵀ * Oᵀ)).trace‖ +
        ‖(ρ * (Oᵀ * O)).trace‖ + ‖(ρ * (O * Oᵀ)).trace‖ + ‖(ρ * (O * Oᵀ)).trace‖ +
        ‖∑ a, ∑ b, ∑ c, ρ c c * O b a * O b a‖ := by
    simp only [zero_add, add_zero]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl))
      le_rfl)) le_rfl)
  linarith

end SpectralContractionLemmas

section InclusionExclusionAndRefinedBounds

variable {I : Type} [Fintype I] [LinearOrder I]

private def countIn3 {J : Type} (x : Fin 3 → J) (t : J) : ℕ :=
  (if x 0 = t then 1 else 0) + (if x 1 = t then 1 else 0) + (if x 2 = t then 1 else 0)

omit [LinearOrder I] in
private theorem countIn3_eq_wordCount (x : TripleWord I) (t : I → Bool) :
    wordCount x t = countIn3 x t := by
  rw [wordCount, Finset.card_filter, Fin.sum_univ_three, countIn3]
  congr!

private theorem oddWords_append_iff (x y : TripleWord I) :
    oddWords (Fin.append x y) = ∅ ↔ ∀ t : I → Bool, Even (countIn3 x t + countIn3 y t) := by
  have hcard (t : I → Bool) :
      (univ.filter fun k : Fin 6 => Fin.append x y k = t).card = countIn3 x t + countIn3 y t := by
    rw [Finset.card_filter, Fin.sum_univ_six, countIn3, countIn3]
    change (((((@ite ℕ (x 0 = t) _ 1 0) + (@ite ℕ (x 1 = t) _ 1 0)) + (@ite ℕ (x 2 = t) _ 1 0)) +
      (@ite ℕ (y 0 = t) _ 1 0)) + (@ite ℕ (y 1 = t) _ 1 0)) + (@ite ℕ (y 2 = t) _ 1 0) = _
    simp only [add_assoc]
    congr!
  simp only [oddWords, Finset.filter_eq_empty_iff, mem_univ, forall_const, hcard, not_not]

/-- Count how many of the 3 coordinate positions of `x` match `![b,a,a]`, `![a,b,a]`, `![a,a,b]`. -/
private def pair3Hit {J : Type} (x : Fin 3 → J) (a b : J) : ℂ :=
  (if x = ![b, a, a] then 1 else 0) +
    (if x = ![a, b, a] then 1 else 0) +
    (if x = ![a, a, b] then 1 else 0)

private theorem pair3Hit_eq_iff {J : Type} (x : Fin 3 → J) (a b : J) :
    pair3Hit x a b =
      (if x 0 = b ∧ x 1 = a ∧ x 2 = a then (1 : ℂ) else 0) +
      (if x 0 = a ∧ x 1 = b ∧ x 2 = a then 1 else 0) +
      (if x 0 = a ∧ x 1 = a ∧ x 2 = b then 1 else 0) := by
  have heq (u v w : J) : (x = ![u, v, w]) ↔ (x 0 = u ∧ x 1 = v ∧ x 2 = w) := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1, h2⟩; funext k; fin_cases k <;> simp [h0, h1, h2]
  simp only [pair3Hit, heq]

private theorem triple_eq_iff {J : Type} (x : Fin 3 → J) (a b c : J) :
    x = ![a, b, c] ↔ x 0 = a ∧ x 1 = b ∧ x 2 = c := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h0, h1, h2⟩; funext k; fin_cases k <;> simp [h0, h1, h2]

private theorem eval_C1_aaa {J : Type} [Fintype J] (u : J) (y : Fin 3 → J) :
    opC1 J ![u, u, u] y = if y = ![u, u, u] then 1 else 0 := by
  simp only [opC1, Matrix.of_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro a _ ha
    have hne : ![u, u, u] ≠ ![a, a, a] := fun h => ha (congrFun h 0).symm
    simp [hne]
  · simp

private theorem eval_C1_aab {J : Type} [Fintype J] {u v : J} (huv : u ≠ v) (y : Fin 3 → J) :
    opC1 J ![u, u, v] y = 0 := by
  simp only [opC1, Matrix.of_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hne : ![u, u, v] ≠ ![a, a, a] := fun h => huv ((congrFun h 0).trans (congrFun h 2).symm)
  simp [hne]

private theorem eval_C1_abc {J : Type} [Fintype J] {u v w : J}
    (huv : u ≠ v) (y : Fin 3 → J) :
    opC1 J ![u, v, w] y = 0 := by
  simp only [opC1, Matrix.of_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hne : ![u, v, w] ≠ ![a, a, a] := fun h => huv ((congrFun h 0).trans (congrFun h 1).symm)
  simp [hne]

private theorem opC4_eval {J : Type} [Fintype J] (x y : Fin 3 → J) :
    opC4 J x y =
      (if y = ![x 0, x 1, x 2] then (1 : ℂ) else 0) +
      (if y = ![x 2, x 0, x 1] then 1 else 0) +
      (if y = ![x 1, x 2, x 0] then 1 else 0) +
      (if y = ![x 1, x 0, x 2] then 1 else 0) +
      (if y = ![x 0, x 2, x 1] then 1 else 0) +
      (if y = ![x 2, x 1, x 0] then 1 else 0) := by
  simp only [opC4, Matrix.of_apply, triple_eq_iff]
  rw [Finset.sum_eq_single (x 0)]
  · rw [Finset.sum_eq_single (x 1)]
    · rw [Finset.sum_eq_single (x 2)]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [Ne.symm ha]
  · simp

private theorem opC4_eval_vec {J : Type} [Fintype J] (a b c : J) (y : Fin 3 → J) :
    opC4 J ![a, b, c] y =
      (if y = ![a, b, c] then (1 : ℂ) else 0) +
      (if y = ![c, a, b] then 1 else 0) +
      (if y = ![b, c, a] then 1 else 0) +
      (if y = ![b, a, c] then 1 else 0) +
      (if y = ![a, c, b] then 1 else 0) +
      (if y = ![c, b, a] then 1 else 0) :=
  opC4_eval ![a, b, c] y

private theorem comp_const3_iff {J : Type} (z : Fin 3 → J) (π : Equiv.Perm (Fin 3)) (a : J) :
    z ∘ π = ![a, a, a] ↔ z = ![a, a, a] := by
  have hconst (i : Fin 3) : (![a, a, a] : Fin 3 → J) i = a := by fin_cases i <;> rfl
  constructor
  · intro h; funext k
    have hk := congrFun h (π.symm k)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hconst] at hk ⊢
    exact hk
  · intro h; subst h; funext k; simp only [Function.comp_apply, hconst]

private theorem opC1_perm {J : Type} [Fintype J] (σ τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → J) :
    opC1 J (x ∘ σ) (y ∘ τ) = opC1 J x y := by
  simp only [opC1, Matrix.of_apply, comp_const3_iff]

private theorem pair3Hit_perm {J : Type} (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → J) (a b : J) :
    pair3Hit (x ∘ σ) a b = pair3Hit x a b := by
  by_cases hab : a = b
  · subst hab
    simp only [pair3Hit, comp_const3_iff]
  · have hsum (z : Fin 3 → J) :
        pair3Hit z a b = ∑ k : Fin 3, if z = Function.update (fun _ => a) k b then (1 : ℂ) else 0 := by
      rw [pair3Hit, Fin.sum_univ_three]
      congr 1; congr 1
      · congr 1; exact propext ⟨fun h => by subst h; funext i; fin_cases i <;> rfl,
          fun h => by subst h; funext i; fin_cases i <;> rfl⟩
      · congr 1; exact propext ⟨fun h => by subst h; funext i; fin_cases i <;> rfl,
          fun h => by subst h; funext i; fin_cases i <;> rfl⟩
      · congr 1; exact propext ⟨fun h => by subst h; funext i; fin_cases i <;> rfl,
          fun h => by subst h; funext i; fin_cases i <;> rfl⟩
    rw [hsum, hsum]
    refine Fintype.sum_equiv σ (fun k => if x ∘ σ = Function.update (fun _ => a) k b then (1 : ℂ) else 0)
      (fun k => if x = Function.update (fun _ => a) k b then (1 : ℂ) else 0) fun k => ?_
    congr 1
    exact propext ⟨fun h => by
        funext i
        have hi := congrFun h (σ.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_apply] at hi ⊢
        rw [hi]
        by_cases hik : i = σ k
        · subst hik; simp
        · have hne : σ.symm i ≠ k := fun heq => hik (by rw [← heq, Equiv.apply_symm_apply])
          simp [hik, hne],
      fun h => by
        funext i
        have hi := congrFun h (σ i)
        simp only [Function.comp_apply, Function.update_apply] at hi ⊢
        rw [hi]
        by_cases hik : i = k
        · subst hik; simp
        · have hne : σ i ≠ σ k := σ.injective.ne hik
          simp [hik, hne]⟩

private theorem opC2_perm {J : Type} [Fintype J] (σ τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → J) :
    opC2 J (x ∘ σ) (y ∘ τ) = opC2 J x y := by
  simp only [opC2, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change pair3Hit (x ∘ σ) a b * pair3Hit (y ∘ τ) a b = pair3Hit x a b * pair3Hit y a b
  rw [pair3Hit_perm, pair3Hit_perm]

private theorem opC3_perm {J : Type} [Fintype J] (σ τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → J) :
    opC3 J (x ∘ σ) (y ∘ τ) = opC3 J x y := by
  simp only [opC3, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change pair3Hit (x ∘ σ) a b * (if y ∘ τ = ![b, b, b] then 1 else 0) +
      (if x ∘ σ = ![b, b, b] then 1 else 0) * pair3Hit (y ∘ τ) a b =
    pair3Hit x a b * (if y = ![b, b, b] then 1 else 0) +
      (if x = ![b, b, b] then 1 else 0) * pair3Hit y a b
  simp only [pair3Hit_perm, comp_const3_iff]

private theorem opC4_perm {J : Type} [Fintype J] (σ τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → J) :
    opC4 J (x ∘ σ) (y ∘ τ) = opC4 J x y := by
  let p1 : Equiv.Perm (Fin 3) := 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  let p6 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p1, p2, p3, p4, p5, p6} := by decide
  have hm1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm2 : p2 ∉ ({p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm3 : p3 ∉ ({p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm4 : p4 ∉ ({p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm5 : p5 ∉ ({p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hsum (u v : Fin 3 → J) :
      opC4 J u v = ∑ π : Equiv.Perm (Fin 3), if v = u ∘ π then (1 : ℂ) else 0 := by
    rw [opC4_eval, huniv, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
    have e1 : u ∘ p1 = ![u 0, u 1, u 2] := by funext k; fin_cases k <;> rfl
    have e2 : u ∘ p2 = ![u 2, u 0, u 1] := by funext k; fin_cases k <;> rfl
    have e3 : u ∘ p3 = ![u 1, u 2, u 0] := by funext k; fin_cases k <;> rfl
    have e4 : u ∘ p4 = ![u 1, u 0, u 2] := by funext k; fin_cases k <;> rfl
    have e5 : u ∘ p5 = ![u 0, u 2, u 1] := by funext k; fin_cases k <;> rfl
    have e6 : u ∘ p6 = ![u 2, u 1, u 0] := by funext k; fin_cases k <;> rfl
    rw [e1, e2, e3, e4, e5, e6]
    ring
  rw [hsum, hsum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ |>.trans (Equiv.mulRight τ⁻¹))
    (fun π => if y ∘ τ = (x ∘ σ) ∘ π then (1 : ℂ) else 0)
    (fun π => if y = x ∘ π then (1 : ℂ) else 0) fun π => ?_
  congr 1
  exact propext ⟨fun h => by
      funext k
      have hk := congrFun h (τ.symm k)
      simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hk,
    fun h => by
      funext k
      have hk := congrFun h (τ k)
      simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hk⟩

private theorem opC5_perm {J : Type} [Fintype J] (σ τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → J) :
    opC5 J (x ∘ σ) (y ∘ τ) = opC5 J x y := by
  simp only [opC5, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hr (z : Fin 3 → J) (u v : J) :
      ((if z = ![u, u, v] then (1 : ℂ) else 0) +
        (if z = ![u, v, u] then 1 else 0) +
        (if z = ![v, u, u] then 1 else 0)) = pair3Hit z u v := by
    rw [pair3Hit]; ring
  rw [hr, hr, hr, hr, pair3Hit_perm, pair3Hit_perm]

private theorem countIn3_perm {J : Type} (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → J) (t : J) :
    countIn3 (x ∘ σ) t = countIn3 x t := by
  have h (z : Fin 3 → J) : countIn3 z t = ∑ k : Fin 3, if z k = t then 1 else 0 := by
    rw [countIn3, Fin.sum_univ_three]
  rw [h, h]
  exact Fintype.sum_equiv σ (fun k => if x (σ k) = t then 1 else 0)
    (fun k => if x k = t then 1 else 0) fun _ => rfl

/-- Every triple `x : Fin 3 → J` can be permuted into one of three canonical shapes:
all equal `![a, a, a]`, pair-plus-singleton `![a, a, b]` (`a ≠ b`), or pairwise distinct. -/
private theorem exists_canonical_triple {J : Type} (x : Fin 3 → J) :
    ∃ σ : Equiv.Perm (Fin 3),
      (∃ a : J, x ∘ σ = ![a, a, a]) ∨
      (∃ a b : J, a ≠ b ∧ x ∘ σ = ![a, a, b]) ∨
      (∃ a b c : J, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ x ∘ σ = ![a, b, c]) := by
  by_cases h01 : x 0 = x 1
  · by_cases h12 : x 1 = x 2
    · refine ⟨1, Or.inl ⟨x 0, ?_⟩⟩
      funext k; fin_cases k <;> simp [h01, h12]
    · refine ⟨1, Or.inr (Or.inl ⟨x 0, x 2, by rwa [h01], ?_⟩)⟩
      funext k; fin_cases k <;> simp [h01]
  · by_cases h02 : x 0 = x 2
    · refine ⟨Equiv.swap (1 : Fin 3) 2, Or.inr (Or.inl ⟨x 0, x 1, h01, ?_⟩)⟩
      funext k; fin_cases k <;> simp [h02, Equiv.swap_apply_def]
    · by_cases h12 : x 1 = x 2
      · refine ⟨Equiv.swap (0 : Fin 3) 2, Or.inr (Or.inl ⟨x 1, x 0, Ne.symm h01, ?_⟩)⟩
        funext k; fin_cases k <;> simp [h12, Equiv.swap_apply_def]
      · refine ⟨1, Or.inr (Or.inr ⟨x 0, x 1, x 2, h01, h12, h02, ?_⟩)⟩
        funext k; fin_cases k <;> rfl

private theorem pair3Hit_aaa {J : Type} (u a b : J) :
    pair3Hit ![u, u, u] a b = if a = u ∧ b = u then 3 else 0 := by
  by_cases h : a = u ∧ b = u
  · rcases h with ⟨rfl, rfl⟩
    simp only [pair3Hit, ite_true, true_and]
    norm_num
  · have h1 : ![u, u, u] ≠ ![b, a, a] := fun heq =>
      h ⟨(congrFun heq 1).symm, (congrFun heq 0).symm⟩
    have h2 : ![u, u, u] ≠ ![a, b, a] := fun heq =>
      h ⟨(congrFun heq 0).symm, (congrFun heq 1).symm⟩
    have h3 : ![u, u, u] ≠ ![a, a, b] := fun heq =>
      h ⟨(congrFun heq 0).symm, (congrFun heq 2).symm⟩
    simp only [pair3Hit, h, h1, h2, h3, ite_false, add_zero]

private theorem pair3Hit_aab {J : Type} {u v : J} (huv : u ≠ v) (a b : J) :
    pair3Hit ![u, u, v] a b = if a = u ∧ b = v then 1 else 0 := by
  simp only [pair3Hit, triple_eq_iff]
  by_cases h : a = u ∧ b = v
  · rcases h with ⟨rfl, rfl⟩
    simp [huv, Ne.symm huv]
  · have h1 : ¬ (u = b ∧ u = a ∧ v = a) := fun ⟨_, h2, h3⟩ => huv (h2.trans h3.symm)
    have h2 : ¬ (u = a ∧ u = b ∧ v = a) := fun ⟨h1, _, h3⟩ => huv (h1.trans h3.symm)
    have h3 : ¬ (u = a ∧ u = a ∧ v = b) := fun ⟨h1, _, h3⟩ => h ⟨h1.symm, h3.symm⟩
    simp [h, h1, h2, h3]

private theorem pair3Hit_abc {J : Type} {u v w : J} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (a b : J) :
    pair3Hit ![u, v, w] a b = 0 := by
  simp only [pair3Hit, triple_eq_iff]
  have h1 : ¬ (u = b ∧ v = a ∧ w = a) := fun ⟨_, h2, h3⟩ => hvw (h2.trans h3.symm)
  have h2 : ¬ (u = a ∧ v = b ∧ w = a) := fun ⟨h1, _, h3⟩ => huw (h1.trans h3.symm)
  have h3 : ¬ (u = a ∧ v = a ∧ w = b) := fun ⟨h1, h2, _⟩ => huv (h1.trans h2.symm)
  simp [h1, h2, h3]

private theorem eval_C2_aaa {J : Type} [Fintype J] (u : J) (y : Fin 3 → J) :
    opC2 J ![u, u, u] y = if y = ![u, u, u] then 9 else 0 := by
  simp only [opC2, Matrix.of_apply]
  have hterm (a b : J) :
      pair3Hit ![u, u, u] a b * pair3Hit y a b =
        if a = u ∧ b = u then 3 * pair3Hit y u u else 0 := by
    rw [pair3Hit_aaa]
    by_cases h : a = u ∧ b = u
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  change (∑ a : J, ∑ b : J, pair3Hit ![u, u, u] a b * pair3Hit y a b) = _
  simp_rw [hterm]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single u]
    · simp only [true_and, ite_true, pair3Hit]
      by_cases hy : y = ![u, u, u]
      · simp [hy]; norm_num
      · simp [hy]
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · simp

private theorem eval_C2_aab {J : Type} [Fintype J] {u v : J} (huv : u ≠ v) (y : Fin 3 → J) :
    opC2 J ![u, u, v] y = pair3Hit y u v := by
  simp only [opC2, Matrix.of_apply]
  change (∑ a : J, ∑ b : J, pair3Hit ![u, u, v] a b * pair3Hit y a b) = _
  have hterm (a b : J) :
      pair3Hit ![u, u, v] a b * pair3Hit y a b =
        if a = u ∧ b = v then pair3Hit y u v else 0 := by
    rw [pair3Hit_aab huv]
    by_cases h : a = u ∧ b = v
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · simp

private theorem eval_C2_abc {J : Type} [Fintype J] {u v w : J}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (y : Fin 3 → J) :
    opC2 J ![u, v, w] y = 0 := by
  simp only [opC2, Matrix.of_apply]
  change (∑ a : J, ∑ b : J, pair3Hit ![u, v, w] a b * pair3Hit y a b) = 0
  simp [pair3Hit_abc huv hvw huw]

private theorem eval_C3_aaa {J : Type} [Fintype J] (u : J) (y : Fin 3 → J) :
    opC3 J ![u, u, u] y =
      (if y = ![u, u, u] then 3 else 0) + ∑ a : J, pair3Hit y a u := by
  simp only [opC3, Matrix.of_apply]
  change (∑ a : J, ∑ b : J,
      (pair3Hit ![u, u, u] a b * (if y = ![b, b, b] then 1 else 0) +
        (if ![u, u, u] = ![b, b, b] then 1 else 0) * pair3Hit y a b)) = _
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · simp_rw [pair3Hit_aaa]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · by_cases hy : y = ![u, u, u] <;> simp [hy]
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · simp
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      have hne : ![u, u, u] ≠ ![b, b, b] := fun h => hb ((congrFun h 0).symm)
      simp [hne]
    · simp

private theorem eval_C3_aab {J : Type} [Fintype J] {u v : J} (huv : u ≠ v) (y : Fin 3 → J) :
    opC3 J ![u, u, v] y = if y = ![v, v, v] then 1 else 0 := by
  simp only [opC3, Matrix.of_apply]
  change (∑ a : J, ∑ b : J,
      (pair3Hit ![u, u, v] a b * (if y = ![b, b, b] then 1 else 0) +
        (if ![u, u, v] = ![b, b, b] then 1 else 0) * pair3Hit y a b)) = _
  have hnot (b : J) : ![u, u, v] ≠ ![b, b, b] := fun h =>
    huv ((congrFun h 0).trans (congrFun h 2).symm)
  simp_rw [pair3Hit_aab huv, hnot, ite_false, zero_mul, add_zero]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · simp

private theorem eval_C3_abc {J : Type} [Fintype J] {u v w : J}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (y : Fin 3 → J) :
    opC3 J ![u, v, w] y = 0 := by
  simp only [opC3, Matrix.of_apply]
  change (∑ a : J, ∑ b : J,
      (pair3Hit ![u, v, w] a b * (if y = ![b, b, b] then 1 else 0) +
        (if ![u, v, w] = ![b, b, b] then 1 else 0) * pair3Hit y a b)) = 0
  have hnot (b : J) : ![u, v, w] ≠ ![b, b, b] := fun h =>
    huv ((congrFun h 0).trans (congrFun h 1).symm)
  simp [pair3Hit_abc huv hvw huw, hnot]

private theorem eval_C5_aaa {J : Type} [Fintype J] (u : J) (y : Fin 3 → J) :
    opC5 J ![u, u, u] y = 3 * ∑ b : J, pair3Hit y b u := by
  simp only [opC5, Matrix.of_apply]
  have hr (z : Fin 3 → J) (a c : J) :
      ((if z = ![a, a, c] then (1 : ℂ) else 0) +
        (if z = ![a, c, a] then 1 else 0) +
        (if z = ![c, a, a] then 1 else 0)) = pair3Hit z a c := by
    rw [pair3Hit]; ring
  simp_rw [hr, pair3Hit_aaa]
  rw [Finset.sum_eq_single u]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single u]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [ha]
  · simp

private theorem eval_C5_aab {J : Type} [Fintype J] {u v : J} (huv : u ≠ v) (y : Fin 3 → J) :
    opC5 J ![u, u, v] y = ∑ b : J, pair3Hit y b v := by
  simp only [opC5, Matrix.of_apply]
  have hr (z : Fin 3 → J) (a c : J) :
      ((if z = ![a, a, c] then (1 : ℂ) else 0) +
        (if z = ![a, c, a] then 1 else 0) +
        (if z = ![c, a, a] then 1 else 0)) = pair3Hit z a c := by
    rw [pair3Hit]; ring
  simp_rw [hr, pair3Hit_aab huv]
  rw [Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [ha]
  · simp

private theorem eval_C5_abc {J : Type} [Fintype J] {u v w : J}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (y : Fin 3 → J) :
    opC5 J ![u, v, w] y = 0 := by
  simp only [opC5, Matrix.of_apply]
  have hr (z : Fin 3 → J) (a c : J) :
      ((if z = ![a, a, c] then (1 : ℂ) else 0) +
        (if z = ![a, c, a] then 1 else 0) +
        (if z = ![c, a, a] then 1 else 0)) = pair3Hit z a c := by
    rw [pair3Hit]; ring
  simp_rw [hr, pair3Hit_abc huv hvw huw]
  simp

private theorem sum_pair3Hit_aaa {J : Type} [Fintype J] (u v : J) :
    (∑ a : J, pair3Hit ![v, v, v] a u) = if u = v then 3 else 0 := by
  simp_rw [pair3Hit_aaa]
  by_cases huv : u = v
  · subst huv
    rw [Finset.sum_eq_single u]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  · simp only [huv, ite_false]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp

private theorem sum_pair3Hit_aab {J : Type} [Fintype J] {p q : J} (hpq : p ≠ q) (u : J) :
    (∑ a : J, pair3Hit ![p, p, q] a u) = if u = q then 1 else 0 := by
  simp_rw [pair3Hit_aab hpq]
  by_cases huq : u = q
  · subst huq
    rw [Finset.sum_eq_single p]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  · simp only [huq, ite_false]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp

private theorem sum_pair3Hit_abc {J : Type} [Fintype J] {p q r : J}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (u : J) :
    (∑ a : J, pair3Hit ![p, q, r] a u) = 0 := by
  simp [pair3Hit_abc hpq hqr hpr]

/-- Combinatorial inclusion-exclusion for Eq. (B7): `4 C⁽ⁱ⁾ - C⁽ⁱⁱ⁾ + C⁽ⁱᵛ⁾` is the exact
`0/1` indicator of equal 3-element multisets `countIn3 x = countIn3 y`. -/
private theorem complex_ie_entry {J : Type} [Fintype J] (x y : Fin 3 → J) :
    ((4 : ℂ) • opC1 J - opC2 J + opC4 J) x y =
      if (∀ t : J, countIn3 x t = countIn3 y t) then 1 else 0 := by
  obtain ⟨σ, hx⟩ := exists_canonical_triple x
  obtain ⟨τ, hy⟩ := exists_canonical_triple y
  have hlhs : ((4 : ℂ) • opC1 J - opC2 J + opC4 J) (x ∘ σ) (y ∘ τ) =
      ((4 : ℂ) • opC1 J - opC2 J + opC4 J) x y := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      opC1_perm, opC2_perm, opC4_perm]
  have hrhs : (∀ t : J, countIn3 (x ∘ σ) t = countIn3 (y ∘ τ) t) ↔
      (∀ t : J, countIn3 x t = countIn3 y t) := by
    simp only [countIn3_perm]
  rw [← hlhs]
  simp only [← hrhs]
  have hcount_eval (u v w t : J) :
      countIn3 ![u, v, w] t = (if u = t then 1 else 0) + (if v = t then 1 else 0) + (if w = t then 1 else 0) :=
    rfl
  rcases hx with ⟨a, hx⟩ | ⟨a, b, hab, hx⟩ | ⟨a, b, c, hab, hbc, hac, hx⟩ <;>
  rcases hy with ⟨p, hy⟩ | ⟨p, q, hpq, hy⟩ | ⟨p, q, r, hpq, hqr, hpr, hy⟩ <;>
  rw [hx, hy] <;>
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  · -- ![a,a,a] vs ![p,p,p]
    rw [eval_C1_aaa, eval_C2_aaa, opC4_eval_vec]
    by_cases hap : a = p
    · subst hap; simp; norm_num
    · have hne : ![p, p, p] ≠ ![a, a, a] := fun h => hap (congrFun h 0).symm
      have hnot : ¬ ∀ t : J, countIn3 ![a, a, a] t = countIn3 ![p, p, p] t := by
        intro h; have := h a; simp [hcount_eval, Ne.symm hap] at this
      simp only [hne, hnot, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,a] vs ![p,p,q] (p ≠ q)
    rw [eval_C1_aaa, eval_C2_aaa, opC4_eval_vec]
    have hne : ![p, p, q] ≠ ![a, a, a] := fun h => hpq ((congrFun h 0).trans (congrFun h 2).symm)
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, a] t = countIn3 ![p, p, q] t := by
      intro h; have := h a; simp only [hcount_eval, ite_true] at this
      by_cases hpa : p = a <;> by_cases hqa : q = a
      · exact hpq (hpa.trans hqa.symm)
      · simp [hpa, hqa] at this
      · simp [hpa, hqa] at this
      · simp [hpa, hqa] at this
    simp only [hne, hnotc, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,a] vs ![p,q,r]
    rw [eval_C1_aaa, eval_C2_aaa, opC4_eval_vec]
    have hne : ![p, q, r] ≠ ![a, a, a] := fun h => hpq ((congrFun h 0).trans (congrFun h 1).symm)
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, a] t = countIn3 ![p, q, r] t := by
      intro h; have := h a; simp only [hcount_eval, ite_true] at this
      by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hra : r = a
      · exact hpq (hpa.trans hqa.symm)
      · exact hpq (hpa.trans hqa.symm)
      · exact hpr (hpa.trans hra.symm)
      · simp [hpa, hqa, hra] at this
      · exact hqr (hqa.trans hra.symm)
      · simp [hpa, hqa, hra] at this
      · simp [hpa, hqa, hra] at this
      · simp [hpa, hqa, hra] at this
    simp only [hne, hnotc, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,b] vs ![p,p,p]
    rw [eval_C1_aab hab, eval_C2_aab hab, pair3Hit_aaa, opC4_eval_vec]
    have hne1 : ![p, p, p] ≠ ![a, a, b] := fun h => hab ((congrFun h 0).symm.trans (congrFun h 2))
    have hne2 : ![p, p, p] ≠ ![b, a, a] := fun h => hab ((congrFun h 1).symm.trans (congrFun h 0))
    have hne3 : ![p, p, p] ≠ ![a, b, a] := fun h => hab ((congrFun h 0).symm.trans (congrFun h 1))
    have hnotab : ¬ (a = p ∧ b = p) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, b] t = countIn3 ![p, p, p] t := by
      intro h; have := h p; simp only [hcount_eval, ite_true] at this
      by_cases hap : a = p <;> by_cases hbp : b = p
      · exact hab (hap.trans hbp.symm)
      · simp [hap, hbp] at this
      · simp [hap, hbp] at this
      · simp [hap, hbp] at this
    simp only [hne1, hne2, hne3, hnotab, hnotc, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,b] vs ![p,p,q] (a ≠ b, p ≠ q)
    rw [eval_C1_aab hab, eval_C2_aab hab, pair3Hit_aab hpq, opC4_eval_vec]
    by_cases hmatch : a = p ∧ b = q
    · rcases hmatch with ⟨rfl, rfl⟩
      have hne1 : ![a, a, b] ≠ ![b, a, a] := fun h => hab (congrFun h 0)
      have hne2 : ![a, a, b] ≠ ![a, b, a] := fun h => hab (congrFun h 1)
      simp only [hne1, hne2, true_and, ite_true, ite_false, mul_zero, zero_sub, add_zero]
      norm_num
    · have hne1 : ![p, p, q] ≠ ![a, a, b] := fun h => hmatch ⟨(congrFun h 0).symm, (congrFun h 2).symm⟩
      have hne2 : ![p, p, q] ≠ ![b, a, a] := fun h => hab ((congrFun h 1).symm.trans (congrFun h 0))
      have hne3 : ![p, p, q] ≠ ![a, b, a] := fun h => hab ((congrFun h 0).symm.trans (congrFun h 1))
      have hnotc : ¬ ∀ t : J, countIn3 ![a, a, b] t = countIn3 ![p, p, q] t := by
        intro h
        have ha := h a; have hb := h b
        simp only [hcount_eval, ite_true, hab, Ne.symm hab, ite_false] at ha hb
        by_cases hap : a = p
        · subst hap
          have hbq : b ≠ q := fun heq => hmatch ⟨rfl, heq⟩
          simp [hab, Ne.symm hbq] at hb
        · simp [Ne.symm hap] at ha
          by_cases hqa : q = a <;> simp [hqa] at ha
      simp only [hmatch, hne1, hne2, hne3, hnotc, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,b] vs ![p,q,r]
    rw [eval_C1_aab hab, eval_C2_aab hab, pair3Hit_abc hpq hqr hpr, opC4_eval_vec]
    have hne1 : ![p, q, r] ≠ ![a, a, b] := fun h => hpq ((congrFun h 0).trans (congrFun h 1).symm)
    have hne2 : ![p, q, r] ≠ ![b, a, a] := fun h => hqr ((congrFun h 1).trans (congrFun h 2).symm)
    have hne3 : ![p, q, r] ≠ ![a, b, a] := fun h => hpr ((congrFun h 0).trans (congrFun h 2).symm)
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, b] t = countIn3 ![p, q, r] t := by
      intro h; have ha := h a
      simp only [hcount_eval, ite_true, Ne.symm hab, ite_false] at ha
      by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hra : r = a
      · exact hpq (hpa.trans hqa.symm)
      · exact hpq (hpa.trans hqa.symm)
      · exact hpr (hpa.trans hra.symm)
      · simp [hpa, hqa, hra] at ha
      · exact hqr (hqa.trans hra.symm)
      · simp [hpa, hqa, hra] at ha
      · simp [hpa, hqa, hra] at ha
      · simp [hpa, hqa, hra] at ha
    simp only [hne1, hne2, hne3, hnotc, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,b,c] vs ![p,p,p]
    rw [eval_C1_abc hab, eval_C2_abc hab hbc hac, opC4_eval_vec]
    have hne1 : ![p, p, p] ≠ ![a, b, c] := fun h => hab ((congrFun h 0).symm.trans (congrFun h 1))
    have hne2 : ![p, p, p] ≠ ![c, a, b] := fun h => hac ((congrFun h 1).symm.trans (congrFun h 0))
    have hne3 : ![p, p, p] ≠ ![b, c, a] := fun h => hbc ((congrFun h 0).symm.trans (congrFun h 1))
    have hne4 : ![p, p, p] ≠ ![b, a, c] := fun h => hab ((congrFun h 1).symm.trans (congrFun h 0))
    have hne5 : ![p, p, p] ≠ ![a, c, b] := fun h => hac ((congrFun h 0).symm.trans (congrFun h 1))
    have hne6 : ![p, p, p] ≠ ![c, b, a] := fun h => hbc ((congrFun h 1).symm.trans (congrFun h 0))
    have hnotc : ¬ ∀ t : J, countIn3 ![a, b, c] t = countIn3 ![p, p, p] t := by
      intro h; have hp := h p; simp only [hcount_eval, ite_true] at hp
      by_cases hap : a = p <;> by_cases hbp : b = p <;> by_cases hcp : c = p
      · exact hab (hap.trans hbp.symm)
      · exact hab (hap.trans hbp.symm)
      · exact hac (hap.trans hcp.symm)
      · simp [hap, hbp, hcp] at hp
      · exact hbc (hbp.trans hcp.symm)
      · simp [hap, hbp, hcp] at hp
      · simp [hap, hbp, hcp] at hp
      · simp [hap, hbp, hcp] at hp
    simp only [hne1, hne2, hne3, hne4, hne5, hne6, hnotc, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,b,c] vs ![p,p,q]
    rw [eval_C1_abc hab, eval_C2_abc hab hbc hac, opC4_eval_vec]
    have hne1 : ![p, p, q] ≠ ![a, b, c] := fun h => hab ((congrFun h 0).symm.trans (congrFun h 1))
    have hne2 : ![p, p, q] ≠ ![c, a, b] := fun h => hac ((congrFun h 1).symm.trans (congrFun h 0))
    have hne3 : ![p, p, q] ≠ ![b, c, a] := fun h => hbc ((congrFun h 0).symm.trans (congrFun h 1))
    have hne4 : ![p, p, q] ≠ ![b, a, c] := fun h => hab ((congrFun h 1).symm.trans (congrFun h 0))
    have hne5 : ![p, p, q] ≠ ![a, c, b] := fun h => hac ((congrFun h 0).symm.trans (congrFun h 1))
    have hne6 : ![p, p, q] ≠ ![c, b, a] := fun h => hbc ((congrFun h 1).symm.trans (congrFun h 0))
    have hnotc : ¬ ∀ t : J, countIn3 ![a, b, c] t = countIn3 ![p, p, q] t := by
      intro h; have hp := h p
      simp only [hcount_eval, ite_true, Ne.symm hpq, ite_false] at hp
      by_cases hap : a = p <;> by_cases hbp : b = p <;> by_cases hcp : c = p
      · exact hab (hap.trans hbp.symm)
      · exact hab (hap.trans hbp.symm)
      · exact hac (hap.trans hcp.symm)
      · simp [hap, hbp, hcp] at hp
      · exact hbc (hbp.trans hcp.symm)
      · simp [hap, hbp, hcp] at hp
      · simp [hap, hbp, hcp] at hp
      · simp [hap, hbp, hcp] at hp
    simp only [hne1, hne2, hne3, hne4, hne5, hne6, hnotc, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,b,c] vs ![p,q,r] (both pairwise distinct)
    rw [eval_C1_abc hab, eval_C2_abc hab hbc hac, opC4_eval_vec]
    simp only [mul_zero, sub_zero, zero_add]
    have hperm_iff :
        (![p, q, r] = ![a, b, c] ∨ ![p, q, r] = ![c, a, b] ∨ ![p, q, r] = ![b, c, a] ∨
          ![p, q, r] = ![b, a, c] ∨ ![p, q, r] = ![a, c, b] ∨ ![p, q, r] = ![c, b, a]) ↔
        ∀ t : J, countIn3 ![a, b, c] t = countIn3 ![p, q, r] t := by
      constructor
      · rintro (h | h | h | h | h | h) t <;> rw [h] <;> simp only [hcount_eval] <;> omega
      · intro hc
        have ha := hc a; have hb := hc b; have hcc := hc c
        simp only [hcount_eval, ite_true, hab, hbc, hac, Ne.symm hab, Ne.symm hbc, Ne.symm hac,
          ite_false] at ha hb hcc
        have hpa : p = a ∨ q = a ∨ r = a := by
          by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2.1, hnot.2.2] at ha
        have hpb : p = b ∨ q = b ∨ r = b := by
          by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2.1, hnot.2.2] at hb
        have hpc : p = c ∨ q = c ∨ r = c := by
          by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2.1, hnot.2.2] at hcc
        rcases hpa with rfl | rfl | rfl <;> rcases hpb with h1 | h1 | h1 <;> rcases hpc with h2 | h2 | h2
        all_goals first
          | exact (hab h1).elim
          | exact (hac h2).elim
          | exact (hbc (h1.symm.trans h2)).elim
          | (subst h1; subst h2; simp)
    by_cases h1 : ![p, q, r] = ![a, b, c]
    · have h2 : ![p, q, r] ≠ ![c, a, b] := fun h => hac ((congrFun h1 0).symm.trans (congrFun h 0))
      have h3 : ![p, q, r] ≠ ![b, c, a] := fun h => hab ((congrFun h1 0).symm.trans (congrFun h 0))
      have h4 : ![p, q, r] ≠ ![b, a, c] := fun h => hab ((congrFun h1 0).symm.trans (congrFun h 0))
      have h5 : ![p, q, r] ≠ ![a, c, b] := fun h => hbc ((congrFun h1 1).symm.trans (congrFun h 1))
      have h6 : ![p, q, r] ≠ ![c, b, a] := fun h => hac ((congrFun h1 0).symm.trans (congrFun h 0))
      have hc := hperm_iff.mp (Or.inl h1)
      simp only [h2, h3, h4, h5, h6, ite_false, add_zero]
      rw [show (if ![p, q, r] = ![a, b, c] then (1 : ℂ) else 0) = 1 by simp [h1]]
      simp [hc]
    · by_cases h2 : ![p, q, r] = ![c, a, b]
      · have h3 : ![p, q, r] ≠ ![b, c, a] := fun h => hbc ((congrFun h 0).symm.trans (congrFun h2 0))
        have h4 : ![p, q, r] ≠ ![b, a, c] := fun h => hbc ((congrFun h 0).symm.trans (congrFun h2 0))
        have h5 : ![p, q, r] ≠ ![a, c, b] := fun h => hac ((congrFun h 0).symm.trans (congrFun h2 0))
        have h6 : ![p, q, r] ≠ ![c, b, a] := fun h => hab ((congrFun h2 1).symm.trans (congrFun h 1))
        have hc := hperm_iff.mp (Or.inr (Or.inl h2))
        simp only [h1, h3, h4, h5, h6, ite_false, add_zero, zero_add]
        rw [show (if ![p, q, r] = ![c, a, b] then (1 : ℂ) else 0) = 1 by simp [h2]]
        simp [hc]
      · by_cases h3 : ![p, q, r] = ![b, c, a]
        · have h4 : ![p, q, r] ≠ ![b, a, c] := fun h => hac ((congrFun h 1).symm.trans (congrFun h3 1))
          have h5 : ![p, q, r] ≠ ![a, c, b] := fun h => hab ((congrFun h 0).symm.trans (congrFun h3 0))
          have h6 : ![p, q, r] ≠ ![c, b, a] := fun h => hbc ((congrFun h3 0).symm.trans (congrFun h 0))
          have hc := hperm_iff.mp (Or.inr (Or.inr (Or.inl h3)))
          simp only [h1, h2, h4, h5, h6, ite_false, add_zero, zero_add]
          rw [show (if ![p, q, r] = ![b, c, a] then (1 : ℂ) else 0) = 1 by simp [h3]]
          simp [hc]
        · by_cases h4 : ![p, q, r] = ![b, a, c]
          · have h5 : ![p, q, r] ≠ ![a, c, b] := fun h => hab ((congrFun h 0).symm.trans (congrFun h4 0))
            have h6 : ![p, q, r] ≠ ![c, b, a] := fun h => hbc ((congrFun h4 0).symm.trans (congrFun h 0))
            have hc := hperm_iff.mp (Or.inr (Or.inr (Or.inr (Or.inl h4))))
            simp only [h1, h2, h3, h5, h6, ite_false, add_zero, zero_add]
            rw [show (if ![p, q, r] = ![b, a, c] then (1 : ℂ) else 0) = 1 by simp [h4]]
            simp [hc]
          · by_cases h5 : ![p, q, r] = ![a, c, b]
            · have h6 : ![p, q, r] ≠ ![c, b, a] := fun h => hac ((congrFun h5 0).symm.trans (congrFun h 0))
              have hc := hperm_iff.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
              simp only [h1, h2, h3, h4, h6, ite_false, add_zero, zero_add]
              rw [show (if ![p, q, r] = ![a, c, b] then (1 : ℂ) else 0) = 1 by simp [h5]]
              simp [hc]
            · by_cases h6 : ![p, q, r] = ![c, b, a]
              · have hc := hperm_iff.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
                simp only [h1, h2, h3, h4, h5, ite_false, add_zero, zero_add]
                rw [show (if ![p, q, r] = ![c, b, a] then (1 : ℂ) else 0) = 1 by simp [h6]]
                simp [hc]
              · have hnotc : ¬ ∀ t : J, countIn3 ![a, b, c] t = countIn3 ![p, q, r] t :=
                  fun hc => by
                    rcases hperm_iff.mpr hc with h | h | h | h | h | h
                    · exact h1 h
                    · exact h2 h
                    · exact h3 h
                    · exact h4 h
                    · exact h5 h
                    · exact h6 h
                simp only [h1, h2, h3, h4, h5, h6, hnotc, ite_false, add_zero]

/-- Combinatorial inclusion-exclusion for Eq. (B8): `16 C⁽ⁱ⁾ - 2 C⁽ⁱⁱ⁾ - 2 C⁽ⁱⁱⁱ⁾ + C⁽ⁱᵛ⁾ + C⁽ᵛ⁾`
is the exact `0/1` indicator of even total multiplicities `∀ t, Even (countIn3 x t + countIn3 y t)`. -/
private theorem real_ie_entry {J : Type} [Fintype J] (x y : Fin 3 → J) :
    ((16 : ℂ) • opC1 J - (2 : ℂ) • opC2 J - (2 : ℂ) • opC3 J + opC4 J + opC5 J) x y =
      if (∀ t : J, Even (countIn3 x t + countIn3 y t)) then 1 else 0 := by
  have hdiff :
      ((16 : ℂ) • opC1 J - (2 : ℂ) • opC2 J - (2 : ℂ) • opC3 J + opC4 J + opC5 J) x y =
        ((4 : ℂ) • opC1 J - opC2 J + opC4 J) x y +
          ((12 : ℂ) • opC1 J - opC2 J - (2 : ℂ) • opC3 J + opC5 J) x y := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hdiff, complex_ie_entry]
  obtain ⟨σ, hx⟩ := exists_canonical_triple x
  obtain ⟨τ, hy⟩ := exists_canonical_triple y
  have hlhs : ((12 : ℂ) • opC1 J - opC2 J - (2 : ℂ) • opC3 J + opC5 J) (x ∘ σ) (y ∘ τ) =
      ((12 : ℂ) • opC1 J - opC2 J - (2 : ℂ) • opC3 J + opC5 J) x y := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      opC1_perm, opC2_perm, opC3_perm, opC5_perm]
  have heq_perm : (∀ t : J, countIn3 (x ∘ σ) t = countIn3 (y ∘ τ) t) ↔
      (∀ t : J, countIn3 x t = countIn3 y t) := by simp only [countIn3_perm]
  have heven_perm : (∀ t : J, Even (countIn3 (x ∘ σ) t + countIn3 (y ∘ τ) t)) ↔
      (∀ t : J, Even (countIn3 x t + countIn3 y t)) := by simp only [countIn3_perm]
  rw [← hlhs]
  simp only [← heq_perm, ← heven_perm]
  have hcount_eval (u v w t : J) :
      countIn3 ![u, v, w] t = (if u = t then 1 else 0) + (if v = t then 1 else 0) + (if w = t then 1 else 0) :=
    rfl
  rcases hx with ⟨a, hx⟩ | ⟨a, b, hab, hx⟩ | ⟨a, b, c, hab, hbc, hac, hx⟩ <;>
  rcases hy with ⟨p, hy⟩ | ⟨p, q, hpq, hy⟩ | ⟨p, q, r, hpq, hqr, hpr, hy⟩ <;>
  rw [hx, hy] <;>
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  · -- ![a,a,a] vs ![p,p,p]
    rw [eval_C1_aaa, eval_C2_aaa, eval_C3_aaa, eval_C5_aaa, sum_pair3Hit_aaa]
    by_cases hap : a = p
    · subst hap
      have hev : ∀ t : J, Even (countIn3 ![a, a, a] t + countIn3 ![a, a, a] t) := fun t => ⟨countIn3 ![a, a, a] t, by omega⟩
      simp [hev]; norm_num
    · have hne : ![p, p, p] ≠ ![a, a, a] := fun h => hap (congrFun h 0).symm
      have hnotc : ¬ ∀ t : J, countIn3 ![a, a, a] t = countIn3 ![p, p, p] t := by
        intro h; have := h a; simp [hcount_eval, Ne.symm hap] at this
      have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, a, a] t + countIn3 ![p, p, p] t) := by
        intro h; rcases h a with ⟨k, hk⟩; simp [hcount_eval, Ne.symm hap] at hk; omega
      simp only [hap, hne, hnotc, hnotev, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,a] vs ![p,p,q] (p ≠ q)
    rw [eval_C1_aaa, eval_C2_aaa, eval_C3_aaa, eval_C5_aaa, sum_pair3Hit_aab hpq]
    have hne : ![p, p, q] ≠ ![a, a, a] := fun h => hpq ((congrFun h 0).trans (congrFun h 2).symm)
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, a] t = countIn3 ![p, p, q] t := by
      intro h; have := h a; simp only [hcount_eval, ite_true] at this
      by_cases hpa : p = a <;> by_cases hqa : q = a
      · exact hpq (hpa.trans hqa.symm)
      · simp [hpa, hqa] at this
      · simp [hpa, hqa] at this
      · simp [hpa, hqa] at this
    by_cases haq : a = q
    · subst haq
      have hev : ∀ t : J, Even (countIn3 ![a, a, a] t + countIn3 ![p, p, a] t) := fun t => by
        simp only [hcount_eval]
        by_cases hat : a = t <;> by_cases hpt : p = t
        · exact (hpq (hpt.trans hat.symm)).elim
        · exact ⟨2, by simp [hat, hpt]⟩
        · exact ⟨1, by simp [hat, hpt]⟩
        · exact ⟨0, by simp [hat, hpt]⟩
      simp only [hne, hnotc, hev, ite_true, ite_false, mul_zero, sub_zero, zero_add, mul_one]
      norm_num
    · have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, a, a] t + countIn3 ![p, p, q] t) := by
        intro h; rcases h a with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, Ne.symm haq, ite_false] at hk
        by_cases hpa : p = a <;> simp [hpa] at hk <;> omega
      simp only [hne, hnotc, haq, hnotev, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,a] vs ![p,q,r]
    rw [eval_C1_aaa, eval_C2_aaa, eval_C3_aaa, eval_C5_aaa, sum_pair3Hit_abc hpq hqr hpr]
    have hne : ![p, q, r] ≠ ![a, a, a] := fun h => hpq ((congrFun h 0).trans (congrFun h 1).symm)
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, a] t = countIn3 ![p, q, r] t := by
      intro h; have := h a; simp only [hcount_eval, ite_true] at this
      by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hra : r = a
      · exact hpq (hpa.trans hqa.symm)
      · exact hpq (hpa.trans hqa.symm)
      · exact hpr (hpa.trans hra.symm)
      · simp [hpa, hqa, hra] at this
      · exact hqr (hqa.trans hra.symm)
      · simp [hpa, hqa, hra] at this
      · simp [hpa, hqa, hra] at this
      · simp [hpa, hqa, hra] at this
    have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, a, a] t + countIn3 ![p, q, r] t) := by
      intro h
      by_cases hpa : p = a
      · rcases h q with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, ← hpa, hpq, Ne.symm hqr, ite_false] at hk
        omega
      · rcases h p with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, Ne.symm hpq, Ne.symm hpr, Ne.symm hpa, ite_false] at hk
        omega
    simp only [hne, hnotc, hnotev, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,b] vs ![p,p,p]
    rw [eval_C1_aab hab, eval_C2_aab hab, pair3Hit_aaa, eval_C3_aab hab, eval_C5_aab hab,
      sum_pair3Hit_aaa]
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, b] t = countIn3 ![p, p, p] t := by
      intro h; have := h p; simp only [hcount_eval, ite_true] at this
      by_cases hap : a = p <;> by_cases hbp : b = p
      · exact hab (hap.trans hbp.symm)
      · simp [hap, hbp] at this
      · simp [hap, hbp] at this
      · simp [hap, hbp] at this
    by_cases hbp : b = p
    · subst hbp
      have hev : ∀ t : J, Even (countIn3 ![a, a, b] t + countIn3 ![b, b, b] t) := fun t => by
        simp only [hcount_eval]
        by_cases hat : a = t <;> by_cases hbt : b = t
        · exact (hab (hat.trans hbt.symm)).elim
        · exact ⟨1, by simp [hat, hbt]⟩
        · exact ⟨2, by simp [hat, hbt]⟩
        · exact ⟨0, by simp [hat, hbt]⟩
      simp only [hab, hnotc, hev, false_and, ite_true, ite_false, mul_zero, sub_zero, zero_add,
        mul_one]
      norm_num
    · have hne : ![p, p, p] ≠ ![b, b, b] := fun h => hbp (congrFun h 0).symm
      have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, a, b] t + countIn3 ![p, p, p] t) := by
        intro h; rcases h b with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, hab, Ne.symm hbp, ite_false] at hk; omega
      simp only [hnotc, hbp, hne, hnotev, and_false, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,b] vs ![p,p,q] (a ≠ b, p ≠ q)
    rw [eval_C1_aab hab, eval_C2_aab hab, pair3Hit_aab hpq, eval_C3_aab hab, eval_C5_aab hab,
      sum_pair3Hit_aab hpq]
    have hne3 : ![p, p, q] ≠ ![b, b, b] := fun h => hpq ((congrFun h 0).trans (congrFun h 2).symm)
    by_cases hbq : b = q
    · subst hbq
      have hev : ∀ t : J, Even (countIn3 ![a, a, b] t + countIn3 ![p, p, b] t) := fun t => by
        simp only [hcount_eval]
        refine ⟨(if a = t then 1 else 0) + (if b = t then 1 else 0) + (if p = t then 1 else 0), by omega⟩
      by_cases hap : a = p
      · subst hap
        simp only [hne3, hev, true_and, ite_true, ite_false, mul_zero, zero_sub, sub_zero]
        ring
      · have hnotc : ¬ ∀ t : J, countIn3 ![a, a, b] t = countIn3 ![p, p, b] t := by
          intro h; have := h a; simp [hcount_eval, Ne.symm hab, Ne.symm hap] at this
        simp only [hne3, hap, hnotc, false_and, ite_true, ite_false, mul_zero, sub_zero, zero_add]
        simp [hev]
    · have hnotc : ¬ ∀ t : J, countIn3 ![a, a, b] t = countIn3 ![p, p, q] t := by
        intro h; have := h b; simp only [hcount_eval, ite_true, hab, Ne.symm hbq, ite_false] at this
        by_cases hpb : p = b <;> simp [hpb] at this
      have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, a, b] t + countIn3 ![p, p, q] t) := by
        intro h; rcases h b with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, hab, Ne.symm hbq, ite_false] at hk
        by_cases hpb : p = b <;> simp [hpb] at hk <;> omega
      simp only [hne3, hbq, hnotc, hnotev, and_false, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,a,b] vs ![p,q,r]
    rw [eval_C1_aab hab, eval_C2_aab hab, pair3Hit_abc hpq hqr hpr, eval_C3_aab hab,
      eval_C5_aab hab, sum_pair3Hit_abc hpq hqr hpr]
    have hne3 : ![p, q, r] ≠ ![b, b, b] := fun h => hpq ((congrFun h 0).trans (congrFun h 1).symm)
    have hnotc : ¬ ∀ t : J, countIn3 ![a, a, b] t = countIn3 ![p, q, r] t := by
      intro h; have := h a
      simp only [hcount_eval, ite_true, Ne.symm hab, ite_false] at this
      by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hra : r = a
      · exact hpq (hpa.trans hqa.symm)
      · exact hpq (hpa.trans hqa.symm)
      · exact hpr (hpa.trans hra.symm)
      · simp [hpa, hqa, hra] at this
      · exact hqr (hqa.trans hra.symm)
      · simp [hpa, hqa, hra] at this
      · simp [hpa, hqa, hra] at this
      · simp [hpa, hqa, hra] at this
    have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, a, b] t + countIn3 ![p, q, r] t) := by
      intro h
      by_cases hpb : p = b
      · rcases h q with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, ← hpb, hpq, Ne.symm hqr, ite_false] at hk
        by_cases haq : a = q <;> simp [haq] at hk <;> omega
      · rcases h p with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, Ne.symm hpq, Ne.symm hpr, Ne.symm hpb, ite_false] at hk
        by_cases hap : a = p <;> simp [hap] at hk <;> omega
    simp only [hne3, hnotc, hnotev, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,b,c] vs ![p,p,p]
    rw [eval_C1_abc hab, eval_C2_abc hab hbc hac, eval_C3_abc hab hbc hac, eval_C5_abc hab hbc hac]
    have hnotc : ¬ ∀ t : J, countIn3 ![a, b, c] t = countIn3 ![p, p, p] t := by
      intro h; have := h p; simp only [hcount_eval, ite_true] at this
      by_cases hap : a = p <;> by_cases hbp : b = p <;> by_cases hcp : c = p
      · exact hab (hap.trans hbp.symm)
      · exact hab (hap.trans hbp.symm)
      · exact hac (hap.trans hcp.symm)
      · simp [hap, hbp, hcp] at this
      · exact hbc (hbp.trans hcp.symm)
      · simp [hap, hbp, hcp] at this
      · simp [hap, hbp, hcp] at this
      · simp [hap, hbp, hcp] at this
    have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, b, c] t + countIn3 ![p, p, p] t) := by
      intro h
      by_cases hap : a = p
      · rcases h b with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, hab, Ne.symm hbc, ← hap, ite_false] at hk
        omega
      · rcases h a with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, Ne.symm hab, Ne.symm hac, Ne.symm hap, ite_false] at hk
        omega
    simp only [hnotc, hnotev, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,b,c] vs ![p,p,q]
    rw [eval_C1_abc hab, eval_C2_abc hab hbc hac, eval_C3_abc hab hbc hac, eval_C5_abc hab hbc hac]
    have hnotc : ¬ ∀ t : J, countIn3 ![a, b, c] t = countIn3 ![p, p, q] t := by
      intro h; have := h p
      simp only [hcount_eval, ite_true, Ne.symm hpq, ite_false] at this
      by_cases hap : a = p <;> by_cases hbp : b = p <;> by_cases hcp : c = p
      · exact hab (hap.trans hbp.symm)
      · exact hab (hap.trans hbp.symm)
      · exact hac (hap.trans hcp.symm)
      · simp [hap, hbp, hcp] at this
      · exact hbc (hbp.trans hcp.symm)
      · simp [hap, hbp, hcp] at this
      · simp [hap, hbp, hcp] at this
      · simp [hap, hbp, hcp] at this
    have hnotev : ¬ ∀ t : J, Even (countIn3 ![a, b, c] t + countIn3 ![p, p, q] t) := by
      intro h
      by_cases haq : a = q
      · rcases h b with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, hab, Ne.symm hbc, ← haq, ite_false] at hk
        by_cases hpb : p = b <;> simp [hpb] at hk <;> omega
      · rcases h a with ⟨k, hk⟩
        simp only [hcount_eval, ite_true, Ne.symm hab, Ne.symm hac, Ne.symm haq, ite_false] at hk
        by_cases hpa : p = a <;> simp [hpa] at hk <;> omega
    simp only [hnotc, hnotev, ite_false, mul_zero, sub_zero, add_zero]
  · -- ![a,b,c] vs ![p,q,r] (both pairwise distinct)
    rw [eval_C1_abc hab, eval_C2_abc hab hbc hac, eval_C3_abc hab hbc hac, eval_C5_abc hab hbc hac]
    have heqv : (∀ t : J, countIn3 ![a, b, c] t = countIn3 ![p, q, r] t) ↔
        (∀ t : J, Even (countIn3 ![a, b, c] t + countIn3 ![p, q, r] t)) := by
      constructor
      · intro hc t; exact ⟨countIn3 ![a, b, c] t, by rw [hc t]⟩
      · intro hev t
        have hle1 : countIn3 ![a, b, c] t ≤ 1 := by
          simp only [hcount_eval]
          by_cases h1 : a = t <;> by_cases h2 : b = t <;> by_cases h3 : c = t
          · exact (hab (h1.trans h2.symm)).elim
          · exact (hab (h1.trans h2.symm)).elim
          · exact (hac (h1.trans h3.symm)).elim
          · simp [h1, h2, h3]
          · exact (hbc (h2.trans h3.symm)).elim
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
        have hle2 : countIn3 ![p, q, r] t ≤ 1 := by
          simp only [hcount_eval]
          by_cases h1 : p = t <;> by_cases h2 : q = t <;> by_cases h3 : r = t
          · exact (hpq (h1.trans h2.symm)).elim
          · exact (hpq (h1.trans h2.symm)).elim
          · exact (hpr (h1.trans h3.symm)).elim
          · simp [h1, h2, h3]
          · exact (hqr (h2.trans h3.symm)).elim
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
        rcases hev t with ⟨k, hk⟩
        omega
    simp only [heqv, mul_zero, sub_zero, add_zero]

/-- Appendix B, Eq. (B7): exact inclusion-exclusion decomposition of the complex third
equatorial projector moment as `(4 C⁽ⁱ⁾ - C⁽ⁱⁱ⁾ + C⁽ⁱᵛ⁾) / 8ⁿ`. -/
theorem complex_third_moment_decomp :
    (Fintype.card (ComplexSeed I) : ℂ)⁻¹ •
        (∑ s : ComplexSeed I,
          vecMulVec (cubeVector (complexPhaseVector s)) (star (cubeVector (complexPhaseVector s)))) =
      ((Fintype.card (I → Bool) : ℂ) ^ 3)⁻¹ •
        ((4 : ℂ) • opC1 (I → Bool) - opC2 (I → Bool) + opC4 (I → Bool)) := by
  rw [complex_operator_moment]
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, complex_ie_entry]
  have heq : (wordCount x = wordCount y) ↔ ∀ t : I → Bool, countIn3 x t = countIn3 y t := by
    simp only [funext_iff, countIn3_eq_wordCount]
  by_cases h : wordCount x = wordCount y
  · have h' := heq.mp h
    simp only [h, h', forall_const, ite_true, mul_one]
  · have h' : ¬ ∀ t : I → Bool, countIn3 x t = countIn3 y t := fun hc => h (heq.mpr hc)
    simp only [h, h', ite_false, mul_zero]

/-- Appendix B, Eq. (B8): exact inclusion-exclusion decomposition of the real third
equatorial projector moment as `(16 C⁽ⁱ⁾ - 2 C⁽ⁱⁱ⁾ - 2 C⁽ⁱⁱⁱ⁾ + C⁽ⁱᵛ⁾ + C⁽ᵛ⁾) / 8ⁿ`. -/
theorem real_third_moment_decomp :
    (Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ •
        (∑ s : PhaseCoefficients I → Bool,
          vecMulVec (cubeVector (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))
            (cubeVector (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))) =
      ((Fintype.card (I → Bool) : ℂ) ^ 3)⁻¹ •
        ((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
          opC4 (I → Bool) + opC5 (I → Bool)) := by
  ext x y
  have hr := congrArg (fun M : Matrix (TripleWord I) (TripleWord I) ℝ => (M x y : ℂ))
    (real_operator_moment (I := I))
  have hlhs :
      (((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ •
          ∑ s : PhaseCoefficients I → Bool,
            vecMulVec (cubeVector (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))
              (cubeVector (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))) x y) =
        ((Fintype.card (PhaseCoefficients I → Bool) : ℝ)⁻¹ •
          ∑ s : PhaseCoefficients I → Bool,
            vecMulVec (cubeVector (realPhaseVector (liftPhase s true)))
              (cubeVector (realPhaseVector (liftPhase s true)))) x y := by
    simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, cubeVector,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
      Complex.ofReal_prod]
  rw [hlhs, hr]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, real_ie_entry,
    apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_zero]
  by_cases h : oddWords (Fin.append x y) = ∅
  · have h' := (oddWords_append_iff x y).mp h
    simp only [h, h', forall_const, ite_true, mul_one]
  · have h' : ¬ ∀ t : I → Bool, Even (countIn3 x t + countIn3 y t) :=
      fun hev => h ((oddWords_append_iff x y).mpr hev)
    simp only [h, h', ite_false, mul_zero]

/-- Appendix B, Eq. (B10): exact three-copy contraction formula for the complex equatorial
second moment `E[(Ô₀^eq)²] = tr((4 C⁽ⁱ⁾ - C⁽ⁱⁱ⁾ + C⁽ⁱᵛ⁾)(ρ ⊗ O₀ ⊗ O₀))`. -/
theorem complex_eq_second_moment_trace (ρ O : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian) :
    ((complexLabelLaw ρ hρ ht).expect (fun s => phaseScore O s ^ 2) : ℂ) =
      (((4 : ℂ) • opC1 (I → Bool) - opC2 (I → Bool) + opC4 (I → Bool)) * tensor3 ρ O O).trace := by
  have hd_ne : (Fintype.card (I → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := I → Bool)
  have hre_quad (A : Matrix (I → Bool) (I → Bool) ℂ) (hA : A.IsHermitian) (s : ComplexSeed I) :
      ((complexQuad A (complexPhase s)).re : ℂ) = complexQuad A (complexPhase s) := by
    have him : (complexQuad A (complexPhase s)).im = 0 := by
      have hconj : (starRingEnd ℂ) (complexQuad A (complexPhase s)) =
          complexQuad A (complexPhase s) := by
        have h1 : (starRingEnd ℂ) (star (complexPhase s) ⬝ᵥ (A *ᵥ complexPhase s)) =
            star (A *ᵥ complexPhase s) ⬝ᵥ complexPhase s := by
          have := congrArg star (Matrix.star_dotProduct (complexPhase s) (A *ᵥ complexPhase s))
          simpa [Complex.star_def] using this
        rw [complexQuad, h1, Matrix.star_mulVec, show Aᴴ = A from hA, Matrix.dotProduct_mulVec]
      have hi := congrArg Complex.im hconj
      simp at hi
      linarith
    exact Complex.ext rfl (by simp [him])
  have h1 : ((complexLabelLaw ρ hρ ht).expect (fun s => phaseScore O s ^ 2) : ℂ) =
      ((Fintype.card (I → Bool) : ℂ) ^ 3) *
        ((Fintype.card (ComplexSeed I) : ℂ)⁻¹ *
          ∑ s : ComplexSeed I,
            complexQuad ρ (complexPhaseVector s) *
              complexQuad O (complexPhaseVector s) *
              complexQuad O (complexPhaseVector s)) := by
    simp only [FinDist.expect, complexLabelLaw, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, phaseScore, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hρq := hre_quad ρ hρ.isHermitian s
    have hOq := hre_quad O hO s
    have hρn : ((Fintype.card (I → Bool) : ℂ) * complexQuad ρ (complexPhaseVector s)) =
        complexQuad ρ (complexPhase s) := by
      have h := normalized_quad ρ s
      have h1 := congrArg ((↑) : ℝ → ℂ) h
      have hre_v : ((complexQuad ρ (complexPhaseVector s)).re : ℂ) =
          complexQuad ρ (complexPhaseVector s) := by
        have hv : complexPhaseVector s =
            ((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹) • complexPhase s := by
          funext w; simp [complexPhaseVector, div_eq_inv_mul]
        have hq : complexQuad ρ (complexPhaseVector s) =
            ((Fintype.card (I → Bool) : ℂ)⁻¹) * complexQuad ρ (complexPhase s) := by
          rw [complexQuad, hv, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hsq : (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
              (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ =
              (Fintype.card (I → Bool) : ℂ)⁻¹ := by
            rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
              Complex.ofReal_natCast]
          calc
            _ = ((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
                  (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹) *
                complexQuad ρ (complexPhase s) := by rw [complexQuad]; ring
            _ = _ := by rw [hsq]
        rw [hq, ← hρq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [← hre_v, ← hρq]
      simpa using h1
    have hOn : ((Fintype.card (I → Bool) : ℂ) * complexQuad O (complexPhaseVector s)) =
        complexQuad O (complexPhase s) := by
      have hv : complexPhaseVector s =
          ((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹) • complexPhase s := by
        funext w; simp [complexPhaseVector, div_eq_inv_mul]
      rw [complexQuad, hv, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hsq : (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
          (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ =
          (Fintype.card (I → Bool) : ℂ)⁻¹ := by
        rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
          Complex.ofReal_natCast]
      calc
        _ = ((Fintype.card (I → Bool) : ℂ) *
              ((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
                (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹)) *
            complexQuad O (complexPhase s) := by rw [complexQuad]; ring
        _ = _ := by rw [hsq, mul_inv_cancel₀ hd_ne, one_mul]
    have hρre : ((star (complexPhaseVector s) ⬝ᵥ (ρ *ᵥ complexPhaseVector s)).re : ℂ) =
        complexQuad ρ (complexPhaseVector s) := by
      have h := normalized_quad ρ s
      have h2 := congrArg ((↑) : ℝ → ℂ) h
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, hρq] at h2
      rw [← hρn] at h2
      exact mul_left_cancel₀ hd_ne h2
    change (↑(Fintype.card (I → Bool)) *
          ((star (complexPhaseVector s) ⬝ᵥ (ρ *ᵥ complexPhaseVector s)).re : ℂ) /
          ↑(Fintype.card (ComplexSeed I))) *
        ((complexQuad O (complexPhase s)).re : ℂ) ^ 2 = _
    rw [hρre, hOq, ← hOn]
    field_simp [hd_ne]
  have h2 :
      ((Fintype.card (ComplexSeed I) : ℂ)⁻¹ *
          ∑ s : ComplexSeed I,
            complexQuad ρ (complexPhaseVector s) *
              complexQuad O (complexPhaseVector s) *
              complexQuad O (complexPhaseVector s)) =
        (((Fintype.card (ComplexSeed I) : ℂ)⁻¹ •
          ∑ s : ComplexSeed I,
            vecMulVec (cubeVector (complexPhaseVector s)) (star (cubeVector (complexPhaseVector s)))) *
          tensor3 ρ O O).trace := by
    have hc := contract_three ![ρ, O, O] complexPhaseVector
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc
    rw [div_eq_inv_mul] at hc
    rw [hc, trace_op_tensor3]
    refine Finset.sum_congr rfl fun ket _ => Finset.sum_congr rfl fun bra _ => ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
      Complex.star_def, smul_eq_mul, cubeVector, map_prod, tripleEntry, div_eq_inv_mul]
    ring
  rw [h1, h2, complex_third_moment_decomp, Matrix.smul_mul, trace_smul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hd_ne), one_mul]

/-- Appendix B, Eq. (B17) (complex): for every density matrix `ρ` and traceless Hermitian `O₀`,
the complex equatorial second moment is at most `14 tr(O₀²)`. -/
theorem complex_eq_second_moment_le_14 (ρ O : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian) (hz : O.trace = 0) :
    (complexLabelLaw ρ hρ ht).expect (fun s => phaseScore O s ^ 2) ≤ 14 * (O * O).trace.re := by
  have htr := complex_eq_second_moment_trace ρ O hρ ht hO
  have hnn : 0 ≤ (complexLabelLaw ρ hρ ht).expect (fun s => phaseScore O s ^ 2) :=
    Finset.sum_nonneg fun s _ => mul_nonneg ((complexLabelLaw ρ hρ ht).nonneg s) (sq_nonneg _)
  have hnorm_eq : (complexLabelLaw ρ hρ ht).expect (fun s => phaseScore O s ^ 2) =
      ‖(((4 : ℂ) • opC1 (I → Bool) - opC2 (I → Bool) + opC4 (I → Bool)) * tensor3 ρ O O).trace‖ := by
    rw [← htr, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hnorm_eq]
  have hsplit :
      (((4 : ℂ) • opC1 (I → Bool) - opC2 (I → Bool) + opC4 (I → Bool)) * tensor3 ρ O O).trace =
        (4 : ℂ) * (opC1 (I → Bool) * tensor3 ρ O O).trace -
          (opC2 (I → Bool) * tensor3 ρ O O).trace +
          (opC4 (I → Bool) * tensor3 ρ O O).trace := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul,
      smul_eq_mul]
  rw [hsplit]
  have hb1 := lemma3_bound_C1 ρ O hρ ht hO
  have hb2 := lemma3_bound_C2 ρ O hρ ht hO hz
  have hb4 := lemma3_bound_C4 ρ O hρ ht hO hz
  have htri :
      ‖(4 : ℂ) * (opC1 (I → Bool) * tensor3 ρ O O).trace -
          (opC2 (I → Bool) * tensor3 ρ O O).trace +
          (opC4 (I → Bool) * tensor3 ρ O O).trace‖ ≤
        4 * ‖(opC1 (I → Bool) * tensor3 ρ O O).trace‖ +
          ‖(opC2 (I → Bool) * tensor3 ρ O O).trace‖ +
          ‖(opC4 (I → Bool) * tensor3 ρ O O).trace‖ := by
    have h4 : ‖(4 : ℂ) * (opC1 (I → Bool) * tensor3 ρ O O).trace‖ =
        4 * ‖(opC1 (I → Bool) * tensor3 ρ O O).trace‖ := by
      rw [norm_mul]; norm_num
    calc
      _ ≤ ‖(4 : ℂ) * (opC1 (I → Bool) * tensor3 ρ O O).trace -
            (opC2 (I → Bool) * tensor3 ρ O O).trace‖ +
          ‖(opC4 (I → Bool) * tensor3 ρ O O).trace‖ := norm_add_le _ _
      _ ≤ (‖(4 : ℂ) * (opC1 (I → Bool) * tensor3 ρ O O).trace‖ +
            ‖(opC2 (I → Bool) * tensor3 ρ O O).trace‖) +
          ‖(opC4 (I → Bool) * tensor3 ρ O O).trace‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = _ := by rw [h4]
  linarith

/-- Appendix B, Eq. (B18): the computational-basis second moment is at most `tr(O₀²)`. -/
theorem comp_second_moment_le (ρ O : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian) :
    (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).variance
        (fun x => (O x x).re) ≤ (O * O).trace.re := by
  have hd := diagonal_variance_le
    (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht))
    (fun x => (O x x).re)
  refine hd.trans ?_
  rw [hermitian_sq_trace_eq_normSq O hO]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : (O x x).re ^ 2 ≤ ‖O x x‖ ^ 2 := by
    nlinarith [Complex.abs_re_le_norm (O x x), abs_nonneg (O x x).re, sq_abs (O x x).re]
  exact h1.trans
    (Finset.single_le_sum (f := fun y => ‖O x y‖ ^ 2) (fun y _ => sq_nonneg _) (mem_univ x))

/-- Appendix B, Eqs. (B17)–(B18): refined complex paired variance bound `Var(Ô) ≤ 15 tr(O₀²)`,
sharpening `ComplexProtocol.complex_variance_le`'s constant `19` to `15`. -/
theorem complex_variance_le_15 (ρ O : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian) :
    (complexPair ρ hρ ht).variance (complexScore O) ≤
      15 * (complexCenter O * complexCenter O).trace.re := by
  let O₀ := complexCenter O
  have hO₀H : O₀.IsHermitian := by
    apply hO.sub
    exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hO₀z : O₀.trace = 0 := by
    have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have htr_re : O.trace = (O.trace.re : ℂ) := by
      have him : O.trace.im = 0 := by
        have h := congrArg Matrix.trace hO
        have hi := congrArg Complex.im h
        simp [Matrix.trace_conjTranspose] at hi
        linarith
      exact Complex.ext rfl (by simp [him])
    simp only [O₀, complexCenter, trace_sub, trace_smul, trace_one, smul_eq_mul]
    conv_lhs => rw [htr_re]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd]
    simp only [Complex.ofReal_re, sub_self]
  have hshift :
      complexScore O₀ = fun x => complexScore O x - O.trace.re / (Fintype.card (I → Bool) : ℝ) := by
    have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hp (s : ComplexSeed I) : phaseScore O₀ s = phaseScore O s - O.trace.re := by
      have hq : complexQuad O₀ (complexPhase s) =
          complexQuad O (complexPhase s) -
            ((O.trace.re / (Fintype.card (I → Bool) : ℝ) : ℝ) : ℂ) * complexQuad 1 (complexPhase s) := by
        simp only [complexQuad, O₀, complexCenter, Matrix.sub_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [phaseScore, hq, Complex.sub_re, Complex.re_ofReal_mul, phase_one, div_mul_cancel₀ _ hd]
      rfl
    funext x
    simp only [complexScore, pairedScore, hO₀z, Complex.zero_re, hp]
    simp only [O₀, complexCenter, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]
    ring
  have hvar_eq : (complexPair ρ hρ ht).variance (complexScore O) =
      (complexPair ρ hρ ht).variance (complexScore O₀) := by
    rw [hshift, variance_sub_const]
  rw [hvar_eq, complexPair, complexScore, paired_score_variance]
  have heq_var : (complexLabelLaw ρ hρ ht).variance (phaseScore O₀) ≤ 14 * (O₀ * O₀).trace.re := by
    rw [FinDist.variance_eq_expect_sq_sub]
    exact (sub_le_self _ (sq_nonneg _)).trans (complex_eq_second_moment_le_14 ρ O₀ hρ ht hO₀H hO₀z)
  have hcomp_var := comp_second_moment_le ρ O₀ hρ ht hO₀H
  linarith

/-- Theorem 2(i) for ESPOVM with the sharpened Appendix B variance constant `15`. -/
theorem complex_confidence_15 {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℂ) (hsym : ∀ z, (obs z).IsHermitian)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (henergy : ∀ z, (complexCenter (obs z) * complexCenter (obs z)).trace.re ≤ energy) :
    let m := medianBlockSize (15 * energy) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    medianFailure (complexPair ρ hρ ht) (fun z => complexScore (obs z))
      (fun z => (ρ * obs z).trace.re) r m ε ≤ δ :=
  shared_shot_median_confidence _ (fun z => complexScore (obs z)) (fun z => (ρ * obs z).trace.re)
    hε hδ (fun z => complex_score_mean ρ (obs z) hρ ht (hsym z))
    (fun z => (complex_variance_le_15 ρ (obs z) hρ ht (hsym z)).trans
      (mul_le_mul_of_nonneg_left (henergy z) (by norm_num)))

/-- Sharpened ESPOVM simultaneous confidence and rounded two-copy budget at variance factor `15`. -/
theorem complex_copy_bound_15 {Z : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℂ) (ha : ∀ z, (obs z).IsHermitian)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1) :
    let v := 15 * maxEnergy obs
    let m := medianBlockSize v ε
    let r := medianHalfWidth (Fintype.card Z) δ
    medianFailure (complexPair ρ hρ ht) (fun z => complexScore (obs z))
      (fun z => (ρ * obs z).trace.re) r m ε ≤ δ ∧
    (pairedCopyBudget (Fintype.card Z) v ε δ : ℝ) ≤
      12 * Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ) * (1 + 16 * v / ε ^ 2) := by
  have hmax (z : Z) : (complexCenter (obs z) * complexCenter (obs z)).trace.re ≤ maxEnergy obs :=
    Finset.le_sup' (fun k => (complexCenter (obs k) * complexCenter (obs k)).trace.re) (mem_univ z)
  have he : 0 ≤ maxEnergy obs := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    refine (frob_normSq_nonneg (complexCenter (obs z)) ?_).trans (hmax z)
    apply (ha z).sub
    exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  exact ⟨complex_confidence_15 ρ hρ ht obs ha hε hδ hmax,
    paired_budget_le Fintype.card_pos (mul_nonneg (by norm_num) he) hδ hd⟩

/-- Appendix B, Eq. (B11): exact three-copy contraction formula for the RESPOVM equatorial
second moment `E[(Ô^req)²] = (1/4) tr((16 C⁽ⁱ⁾ - 2 C⁽ⁱⁱ⁾ - 2 C⁽ⁱⁱⁱ⁾ + C⁽ⁱᵛ⁾ + C⁽ᵛ⁾)(ρ ⊗ O ⊗ O))`. -/
theorem real_eq_second_moment_trace (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (O : Matrix (I → Bool) (I → Bool) ℝ) :
    ((equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).expect
        (fun s => (QuadraticMatrix.quad O (phaseBits s) / 2) ^ 2) : ℂ) =
      (1 / 4 : ℂ) *
        (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
          opC4 (I → Bool) + opC5 (I → Bool)) *
          tensor3 ρ (complexify O) (complexify O)).trace := by
  have hd_ne : (Fintype.card (I → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := I → Bool)
  have hreal_quad (s : PhaseCoefficients I → Bool) :
      (QuadraticMatrix.quad O (phaseBits (liftPhase s true)) : ℂ) =
        (Fintype.card (I → Bool) : ℂ) *
          complexQuad (complexify O) (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) := by
    rw [QuadraticMatrix.quad_eq_dot, complexQuad]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
      realPhaseVector, Pi.smul_apply, smul_eq_mul, sign_bits, complexify, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
    have hsq : (Fintype.card (I → Bool) : ℂ) *
        ((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
          (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹) = 1 := by
      rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
        Complex.ofReal_natCast, mul_inv_cancel₀ hd_ne]
    calc
      (phaseSign (liftPhase s true) i : ℂ) * ((O i j : ℂ) * (phaseSign (liftPhase s true) j : ℂ))
        = 1 * ((phaseSign (liftPhase s true) i : ℂ) * ((O i j : ℂ) * (phaseSign (liftPhase s true) j : ℂ))) :=
          (one_mul _).symm
      _ = _ := by rw [← hsq]; ring
  have hρ_quad (s : PhaseCoefficients I → Bool) :
      ((star fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
          (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) =
        (((star fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
          (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))).re : ℂ) := by
    have him : ((star fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
        (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))).im = 0 := by
      have h1 : (starRingEnd ℂ) ((star fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
          (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) =
          star (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
            (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) := by
        have := congrArg star (Matrix.star_dotProduct
          (fun z => (realPhaseVector (liftPhase s true) z : ℂ))
          (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ)))
        simpa [Complex.star_def] using this
      have hself : (starRingEnd ℂ) ((star fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
          (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) =
          (star fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
            (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ)) := by
        rw [h1, Matrix.star_mulVec, show ρᴴ = ρ from hρ.isHermitian, Matrix.dotProduct_mulVec]
      have hi := congrArg Complex.im hself
      simp at hi
      linarith
    exact Complex.ext rfl (by simp [him])
  have hquot :
      (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).expect
          (fun s => (QuadraticMatrix.quad O (phaseBits s) / 2) ^ 2) =
        ∑ s : PhaseCoefficients I → Bool,
          ((Fintype.card (I → Bool) : ℝ) *
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))).re /
            (Fintype.card (PhaseCoefficients I → Bool) : ℝ)) *
            (QuadraticMatrix.quad O (phaseBits (liftPhase s true)) / 2) ^ 2 := by
    rw [FinDist.expect]
    rw [← Equiv.sum_comp (liftPhaseEquiv I).symm]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, liftPhaseEquiv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hq_inv : QuadraticMatrix.quad O (phaseBits (liftPhase s false)) =
        QuadraticMatrix.quad O (phaseBits (liftPhase s true)) :=
      quad_global_sign O s false
    have hmass := quotient_born_mass (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht) s
    have hnorm :
        QuadraticMatrix.quad (realPart ρ) (phaseBits (liftPhase s true)) /
            (Fintype.card (PhaseCoefficients I → Bool) : ℝ) =
          (Fintype.card (I → Bool) : ℝ) *
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))).re /
            (Fintype.card (PhaseCoefficients I → Bool) : ℝ) := by
      have h1 := normalized_phase_probability ρ hρ ht (liftPhase s true)
      have h2 := real_equat_probability ρ hρ ht (liftPhase s true)
      have h3 := real_vector_quadratic ρ (fun z => boolSign (phaseBits (liftPhase s true) z))
      rw [QuadraticMatrix.quad_eq_dot, ← h3]
      have hcard : (Fintype.card (SignCube (PhaseTerm I)) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero (α := SignCube (PhaseTerm I))
      have hEq : (star (fun z => (boolSign (phaseBits (liftPhase s true) z) : ℂ)) ⬝ᵥ
            (ρ *ᵥ fun z => (boolSign (phaseBits (liftPhase s true) z) : ℂ))).re =
          (Fintype.card (I → Bool) : ℝ) *
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))).re := by
        have := h1.symm.trans h2
        exact (div_left_inj' hcard).mp this.symm
      rw [hEq]
    change ((equatLaw (realPart ρ) _ _).prob (liftPhase s true) *
          (QuadraticMatrix.quad O (phaseBits (liftPhase s true)) / 2) ^ 2 +
        (equatLaw (realPart ρ) _ _).prob (liftPhase s false) *
          (QuadraticMatrix.quad O (phaseBits (liftPhase s false)) / 2) ^ 2) = _
    rw [hq_inv, ← add_mul, add_comm, hmass, hnorm]
  rw [hquot]
  have h1 :
      (((∑ s : PhaseCoefficients I → Bool,
          ((Fintype.card (I → Bool) : ℝ) *
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))).re /
            (Fintype.card (PhaseCoefficients I → Bool) : ℝ)) *
            (QuadraticMatrix.quad O (phaseBits (liftPhase s true)) / 2) ^ 2) : ℝ) : ℂ) =
      (1 / 4 : ℂ) * ((Fintype.card (I → Bool) : ℂ) ^ 3) *
        ((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ *
          ∑ s : PhaseCoefficients I → Bool,
            complexQuad ρ (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) *
              complexQuad (complexify O) (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) *
              complexQuad (complexify O) (fun z => (realPhaseVector (liftPhase s true) z : ℂ))) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hρ_quad s, hreal_quad s]
    change _ = (1 / 4 : ℂ) * (Fintype.card (I → Bool) : ℂ) ^ 3 *
      ((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ *
        ((star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
            (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) *
          complexQuad (complexify O) (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) *
          complexQuad (complexify O) (fun z => (realPhaseVector (liftPhase s true) z : ℂ))))
    ring
  have h2 :
      ((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ *
          ∑ s : PhaseCoefficients I → Bool,
            complexQuad ρ (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) *
              complexQuad (complexify O) (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) *
              complexQuad (complexify O) (fun z => (realPhaseVector (liftPhase s true) z : ℂ))) =
        (((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ •
          ∑ s : PhaseCoefficients I → Bool,
            vecMulVec (cubeVector (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))
              (cubeVector (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))) *
          tensor3 ρ (complexify O) (complexify O)).trace := by
    have hc := contract_three ![ρ, complexify O, complexify O]
      (fun s : PhaseCoefficients I → Bool => fun z => (realPhaseVector (liftPhase s true) z : ℂ))
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc
    rw [div_eq_inv_mul] at hc
    rw [hc, trace_op_tensor3]
    refine Finset.sum_congr rfl fun ket _ => Finset.sum_congr rfl fun bra _ => ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, cubeVector,
      tripleEntry, div_eq_inv_mul, Complex.conj_ofReal]
    ring
  rw [h1, h2, real_third_moment_decomp, Matrix.smul_mul, trace_smul, smul_eq_mul]
  calc
    (1 / 4 : ℂ) * (Fintype.card (I → Bool) : ℂ) ^ 3 *
        (((Fintype.card (I → Bool) : ℂ) ^ 3)⁻¹ *
          (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
            opC4 (I → Bool) + opC5 (I → Bool)) *
            tensor3 ρ (complexify O) (complexify O)).trace)
      = (1 / 4 : ℂ) * ((Fintype.card (I → Bool) : ℂ) ^ 3 * ((Fintype.card (I → Bool) : ℂ) ^ 3)⁻¹) *
          (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
            opC4 (I → Bool) + opC5 (I → Bool)) *
            tensor3 ρ (complexify O) (complexify O)).trace := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 3 hd_ne), mul_one]

/-- Appendix B, Eq. (B11) & Eq. (B17) (real): the RESPOVM equatorial second moment equals
`(1/4) tr((16 C⁽ⁱ⁾ - 2 C⁽ⁱⁱ⁾ - 2 C⁽ⁱⁱⁱ⁾ + C⁽ⁱᵛ⁾ + C⁽ᵛ⁾)(ρ ⊗ O₀ ⊗ O₀))` and is at most
`13 tr(O₀²)` for every density matrix `ρ` and traceless real symmetric `O₀`. -/
theorem real_eq_second_moment_le_13 (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (O : Matrix (I → Bool) (I → Bool) ℝ) (hO : ∀ i j, O j i = O i j) (hz : O.trace = 0) :
    ((equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).expect
        (fun s => (QuadraticMatrix.quad O (phaseBits s) / 2) ^ 2) : ℂ) =
      (1 / 4 : ℂ) *
        (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
          opC4 (I → Bool) + opC5 (I → Bool)) *
          tensor3 ρ (complexify O) (complexify O)).trace ∧
    (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).expect
        (fun s => (QuadraticMatrix.quad O (phaseBits s) / 2) ^ 2) ≤
      13 * (O * O).trace := by
  have hO_herm : (complexify O).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, complexify, hO i j]
  have hO_tr : (complexify O).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, complexify, ← Complex.ofReal_sum]
    simpa [Matrix.trace, Matrix.diag_apply] using hz
  have hO_sq_tr : ((complexify O) * (complexify O)).trace.re = (O * O).trace := by
    have hmul : complexify O * complexify O = complexify (O * O) := by
      ext i j; simp [complexify, Matrix.mul_apply]
    rw [hmul]
    simp [Matrix.trace, Matrix.diag_apply, complexify]
  have htrace_eq := real_eq_second_moment_trace ρ hρ ht O
  refine ⟨htrace_eq, ?_⟩
  have hnn : 0 ≤ (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).expect
      (fun s => (QuadraticMatrix.quad O (phaseBits s) / 2) ^ 2) :=
    Finset.sum_nonneg fun s _ => mul_nonneg ((equatLaw _ _ _).nonneg s) (sq_nonneg _)
  have hnorm_eq :
      (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).expect
        (fun s => (QuadraticMatrix.quad O (phaseBits s) / 2) ^ 2) =
      (1 / 4 : ℝ) *
        ‖(((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
          opC4 (I → Bool) + opC5 (I → Bool)) *
          tensor3 ρ (complexify O) (complexify O)).trace‖ := by
    have h1 := congrArg norm htrace_eq
    rw [Complex.norm_real, Real.norm_of_nonneg hnn, norm_mul] at h1
    have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rwa [hq] at h1
  rw [hnorm_eq, ← hO_sq_tr]
  have hsplit :
      (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
          opC4 (I → Bool) + opC5 (I → Bool)) *
          tensor3 ρ (complexify O) (complexify O)).trace =
        (16 : ℂ) * (opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
          (2 : ℂ) * (opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
          (2 : ℂ) * (opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace +
          (opC4 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace +
          (opC5 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul,
      smul_eq_mul]
  rw [hsplit]
  have hb1 := lemma3_bound_C1 ρ (complexify O) hρ ht hO_herm
  have hb2 := lemma3_bound_C2 ρ (complexify O) hρ ht hO_herm hO_tr
  have hb3 := lemma3_bound_C3 ρ (complexify O) hρ ht hO_herm
  have hb4 := lemma3_bound_C4 ρ (complexify O) hρ ht hO_herm hO_tr
  have hb5 := lemma3_bound_C5 ρ (complexify O) hρ ht hO_herm hO_tr
  have h16 : ‖(16 : ℂ) * (opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ =
      16 * ‖(opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ := by
    rw [norm_mul]; norm_num
  have h2a : ‖(2 : ℂ) * (opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ =
      2 * ‖(opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ := by
    rw [norm_mul]; norm_num
  have h2b : ‖(2 : ℂ) * (opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ =
      2 * ‖(opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ := by
    rw [norm_mul]; norm_num
  have htri :
      ‖(16 : ℂ) * (opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
          (2 : ℂ) * (opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
          (2 : ℂ) * (opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace +
          (opC4 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace +
          (opC5 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ ≤
        16 * ‖(opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
          2 * ‖(opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
          2 * ‖(opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
          ‖(opC4 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
          ‖(opC5 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ := by
    calc
      _ ≤ ‖(16 : ℂ) * (opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
            (2 : ℂ) * (opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
            (2 : ℂ) * (opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace +
            (opC4 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
          ‖(opC5 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ := norm_add_le _ _
      _ ≤ (‖(16 : ℂ) * (opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
              (2 : ℂ) * (opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
              (2 : ℂ) * (opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
            ‖(opC4 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖) +
          ‖(opC5 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖(16 : ℂ) * (opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace -
                (2 : ℂ) * (opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
              ‖(2 : ℂ) * (opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖) +
            ‖(opC4 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖) +
          ‖(opC5 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖(16 : ℂ) * (opC1 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ +
                ‖(2 : ℂ) * (opC2 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖) +
              ‖(2 : ℂ) * (opC3 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖) +
            ‖(opC4 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖) +
          ‖(opC5 (I → Bool) * tensor3 ρ (complexify O) (complexify O)).trace‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by rw [h16, h2a, h2b]
  linarith

end InclusionExclusionAndRefinedBounds

section MaximallyMixedContractions

variable {J : Type} [Fintype J]

/-- Appendix E.3, Eq. (E53) & Eq. (E55): substituting the maximally mixed state `I / d`
into the complex third-moment operator yields `tr(σ)² + tr(σ²) - ∑_x σ_{xx}²`. -/
theorem complex_third_moment_maxmixed [Nonempty J] (σ : Matrix J J ℂ) :
    (((4 : ℂ) • opC1 J - opC2 J + opC4 J) *
        tensor3 ((Fintype.card J : ℂ)⁻¹ • (1 : Matrix J J ℂ)) σ σ).trace =
      σ.trace ^ 2 + (σ * σ).trace - ∑ x : J, σ x x ^ 2 := by
  have hd : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  let ρ : Matrix J J ℂ := (Fintype.card J : ℂ)⁻¹ • (1 : Matrix J J ℂ)
  have hρ_apply (x y : J) : ρ x y = if x = y then (Fintype.card J : ℂ)⁻¹ else 0 := by
    by_cases h : x = y
    · subst h; simp [ρ]
    · simp [ρ, h]
  have hsplit :
      (((4 : ℂ) • opC1 J - opC2 J + opC4 J) * tensor3 ρ σ σ).trace =
        (4 : ℂ) * (opC1 J * tensor3 ρ σ σ).trace -
          (opC2 J * tensor3 ρ σ σ).trace +
          (opC4 J * tensor3 ρ σ σ).trace := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul,
      smul_eq_mul]
  rw [hsplit, trace_opC1_tensor3, trace_opC2_tensor3, trace_opC4_tensor3]
  have hD : (∑ a : J, ρ a a * σ a a * σ a a) = (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hρ_apply]; simp [sq]; ring
  have hC2_1 : (∑ a : J, ∑ b : J, ρ b b * σ a a * σ a a) = ∑ a : J, σ a a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (∑ b : J, ρ b b * σ a a * σ a a) = (∑ b : J, (Fintype.card J : ℂ)⁻¹) * σ a a ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hρ_apply]; simp [sq]; ring
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd, one_mul]
  have hC2_2 : (∑ a : J, ∑ b : J, ρ b a * σ a b * σ a a) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp [sq]; ring
    · intro b _ hba; rw [hρ_apply]; simp [hba]
    · simp
  have hC2_3 : (∑ a : J, ∑ b : J, ρ b a * σ a a * σ a b) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [← hC2_2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC2_4 : (∑ a : J, ∑ b : J, ρ a b * σ b a * σ a a) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp [sq]; ring
    · intro b _ hba; rw [hρ_apply]; simp [Ne.symm hba]
    · simp
  have hC2_5 : (∑ a : J, ∑ b : J, ρ a a * σ b b * σ a a) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hρ_apply]; simp; ring
  have hC2_6 : (∑ a : J, ∑ b : J, ρ a a * σ b a * σ a b) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hρ_apply]; simp; ring
  have hC2_7 : (∑ a : J, ∑ b : J, ρ a b * σ a a * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [← hC2_4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC2_8 : (∑ a : J, ∑ b : J, ρ a a * σ a b * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    rw [← hC2_6]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC2_9 : (∑ a : J, ∑ b : J, ρ a a * σ a a * σ b b) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    rw [← hC2_5]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC4_1 : (∑ a : J, ∑ b : J, ∑ c : J, ρ a a * σ b b * σ c c) = σ.trace ^ 2 := by
    have hinner (a : J) : (∑ b : J, ∑ c : J, ρ a a * σ b b * σ c c) =
        (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hρ_apply]; simp; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hC4_2 : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * σ a b * σ b c) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp; ring
    · intro c _ hca; rw [hρ_apply]; simp [hca]
    · simp
  have hC4_3 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * σ c b * σ a c) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hρ_apply]; simp; ring
    · intro b _ hba
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hρ_apply]; simp [hba]
    · simp
  have hC4_4 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * σ a b * σ c c) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hρ_apply]; simp; ring
    · intro b _ hba
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hρ_apply]; simp [hba]
    · simp
  have hC4_5 : (∑ a : J, ∑ b : J, ∑ c : J, ρ a a * σ c b * σ b c) = (σ * σ).trace := by
    have hinner (a : J) : (∑ b : J, ∑ c : J, ρ a a * σ c b * σ b c) =
        (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hρ_apply]; simp; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hC4_6 : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * σ b b * σ a c) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp; ring
    · intro c _ hca; rw [hρ_apply]; simp [hca]
    · simp
  rw [hD, hC2_1, hC2_2, hC2_3, hC2_4, hC2_5, hC2_6, hC2_7, hC2_8, hC2_9,
    hC4_1, hC4_2, hC4_3, hC4_4, hC4_5, hC4_6]
  ring

/-- Appendix E.3, Eqs. (E41)–(E42): substituting the maximally mixed state `I / d`
into the real third-moment operator yields
`(1/4)(tr(σ)² + tr(σ²) + tr(σ σᵀ) - 2 ∑_x σ_{xx}²)`. -/
theorem real_third_moment_maxmixed [Nonempty J] (σ : Matrix J J ℂ) :
    (1 / 4 : ℂ) *
        (((16 : ℂ) • opC1 J - (2 : ℂ) • opC2 J - (2 : ℂ) • opC3 J + opC4 J + opC5 J) *
          tensor3 ((Fintype.card J : ℂ)⁻¹ • (1 : Matrix J J ℂ)) σ σ).trace =
      (1 / 4 : ℂ) * (σ.trace ^ 2 + (σ * σ).trace + (σ * σᵀ).trace - 2 * ∑ x : J, σ x x ^ 2) := by
  have hd : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  let ρ : Matrix J J ℂ := (Fintype.card J : ℂ)⁻¹ • (1 : Matrix J J ℂ)
  have hρ_apply (x y : J) : ρ x y = if x = y then (Fintype.card J : ℂ)⁻¹ else 0 := by
    by_cases h : x = y
    · subst h; simp [ρ]
    · simp [ρ, h]
  have hsplit :
      (((16 : ℂ) • opC1 J - (2 : ℂ) • opC2 J - (2 : ℂ) • opC3 J + opC4 J + opC5 J) *
          tensor3 ρ σ σ).trace =
        (((4 : ℂ) • opC1 J - opC2 J + opC4 J) * tensor3 ρ σ σ).trace +
          (12 : ℂ) * (opC1 J * tensor3 ρ σ σ).trace -
          (opC2 J * tensor3 ρ σ σ).trace -
          (2 : ℂ) * (opC3 J * tensor3 ρ σ σ).trace +
          (opC5 J * tensor3 ρ σ σ).trace := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul,
      smul_eq_mul]
    ring
  rw [hsplit, complex_third_moment_maxmixed, trace_opC1_tensor3, trace_opC2_tensor3,
    trace_opC3_tensor3, trace_opC5_tensor3]
  have hD : (∑ a : J, ρ a a * σ a a * σ a a) = (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hρ_apply]; simp [sq]; ring
  have hC2_1 : (∑ a : J, ∑ b : J, ρ b b * σ a a * σ a a) = ∑ a : J, σ a a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (∑ b : J, ρ b b * σ a a * σ a a) = (∑ b : J, (Fintype.card J : ℂ)⁻¹) * σ a a ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hρ_apply]; simp [sq]; ring
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd, one_mul]
  have hC2_2 : (∑ a : J, ∑ b : J, ρ b a * σ a b * σ a a) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp [sq]; ring
    · intro b _ hba; rw [hρ_apply]; simp [hba]
    · simp
  have hC2_3 : (∑ a : J, ∑ b : J, ρ b a * σ a a * σ a b) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [← hC2_2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC2_4 : (∑ a : J, ∑ b : J, ρ a b * σ b a * σ a a) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp [sq]; ring
    · intro b _ hba; rw [hρ_apply]; simp [Ne.symm hba]
    · simp
  have hC2_5 : (∑ a : J, ∑ b : J, ρ a a * σ b b * σ a a) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hρ_apply]; simp; ring
  have hC2_6 : (∑ a : J, ∑ b : J, ρ a a * σ b a * σ a b) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hρ_apply]; simp; ring
  have hC2_7 : (∑ a : J, ∑ b : J, ρ a b * σ a a * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [← hC2_4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC2_8 : (∑ a : J, ∑ b : J, ρ a a * σ a b * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    rw [← hC2_6]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC2_9 : (∑ a : J, ∑ b : J, ρ a a * σ a a * σ b b) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    rw [← hC2_5]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC3_1 : (∑ a : J, ∑ b : J, ρ b b * σ b a * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σᵀ).trace := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hρ_apply]; simp; ring
  have hC3_2 : (∑ a : J, ∑ b : J, ρ b a * σ b b * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp [sq]; ring
    · intro b _ hba; rw [hρ_apply]; simp [hba]
    · simp
  have hC3_3 : (∑ a : J, ∑ b : J, ρ b a * σ b a * σ b b) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [← hC3_2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC3_4 : (∑ a : J, ∑ b : J, ρ b b * σ a b * σ a b) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hρ_apply]; simp; ring
  have hC3_5 : (∑ a : J, ∑ b : J, ρ a b * σ b b * σ a b) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp [sq]; ring
    · intro b _ hba; rw [hρ_apply]; simp [Ne.symm hba]
    · simp
  have hC3_6 : (∑ a : J, ∑ b : J, ρ a b * σ a b * σ b b) =
      (Fintype.card J : ℂ)⁻¹ * ∑ a : J, σ a a ^ 2 := by
    rw [← hC3_5]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hC5_1 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * σ b a * σ c c) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hρ_apply]; simp; ring
    · intro b _ hba
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hρ_apply]; simp [hba]
    · simp
  have hC5_2 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * σ c a * σ b c) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hρ_apply]; simp; ring
    · intro b _ hba
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hρ_apply]; simp [hba]
    · simp
  have hC5_3 : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * σ b a * σ b c) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σᵀ).trace := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [hρ_apply]; simp; ring
    · intro c _ hca; rw [hρ_apply]; simp [hca]
    · simp
  have hC5_4 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * σ b c * σ c a) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σ).trace := by
    rw [← hC5_2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hC5_5 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b a * σ c c * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * σ.trace ^ 2 := by
    rw [← hC5_1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hC5_6 : (∑ a : J, ∑ b : J, ∑ c : J, ρ c a * σ b c * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σᵀ).trace := by
    rw [← hC5_3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hC5_7 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b c * σ b a * σ c a) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σᵀ).trace := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [hρ_apply]; simp; ring
    · intro c _ hcb; rw [hρ_apply]; simp [Ne.symm hcb]
    · simp
  have hC5_8 : (∑ a : J, ∑ b : J, ∑ c : J, ρ b c * σ c a * σ b a) =
      (Fintype.card J : ℂ)⁻¹ * (σ * σᵀ).trace := by
    rw [← hC5_7]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hC5_9 : (∑ a : J, ∑ b : J, ∑ c : J, ρ c c * σ b a * σ b a) = (σ * σᵀ).trace := by
    have hswap : (∑ a : J, ∑ b : J, ∑ c : J, ρ c c * σ b a * σ b a) =
        ∑ c : J, ∑ b : J, ∑ a : J, ρ c c * σ b a * σ b a := by
      calc
        (∑ a : J, ∑ b : J, ∑ c : J, ρ c c * σ b a * σ b a)
          = ∑ b : J, ∑ a : J, ∑ c : J, ρ c c * σ b a * σ b a := Finset.sum_comm
        _ = ∑ b : J, ∑ c : J, ∑ a : J, ρ c c * σ b a * σ b a :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c : J, ∑ b : J, ∑ a : J, ρ c c * σ b a * σ b a := Finset.sum_comm
    rw [hswap]
    have hinner (c : J) : (∑ b : J, ∑ a : J, ρ c c * σ b a * σ b a) =
        (Fintype.card J : ℂ)⁻¹ * (σ * σᵀ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hρ_apply]; simp; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [hD, hC2_1, hC2_2, hC2_3, hC2_4, hC2_5, hC2_6, hC2_7, hC2_8, hC2_9,
    hC3_1, hC3_2, hC3_3, hC3_4, hC3_5, hC3_6,
    hC5_1, hC5_2, hC5_3, hC5_4, hC5_5, hC5_6, hC5_7, hC5_8, hC5_9]
  ring

end MaximallyMixedContractions

end QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentBounds
