module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram
public import QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
public import QatlibClassicalShadows.Papers.MUBShadowWC23.UniformChannel
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The complete measurement frame of the field-selected Clifford circuits

The independent Z setting has computational projectors. Each field element
labels one phase-tableau measurement. Reindexing the physical words gives
the public complete-MUB interface used by the shadow moment theorems.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical
open Module Matrix
open Qatlib.Papers.MUBShadowWC23.UniformChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
open QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
open QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram
open QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement

variable {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- Word labeling for the d computational coordinates in the complete MUB interface. -/
def words (n : ℕ) : Fin (2^n) ≃ Word n :=
  (Fintype.equivFinOfCardEq (by simp [Word, Fintype.card_pi])).symm

/-- The extra setting selects computational Z, and each remaining setting selects a field label. -/
def settings (b : Basis (Fin n) (ZMod 2) K) : Fin (2^n+1) ≃ Option K :=
  (finSuccEquiv (2^n)).trans ((words n).trans b.equivFun.symm.toEquiv).optionCongr

/-- Measured effect on physical words, before any relabeling of matrix indices. -/
def physical (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (s : Option K) (x : Word n) :
    Matrix (Word n) (Word n) ℂ :=
  match s with
  | none => single x x 1
  | some v => effect (mask b k v) x

private theorem phys_complete (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (s : Option K) :
    (∑ x, physical b k s x) = 1 := by
  cases s with
  | none => exact sum_single_one
  | some v => exact effect_complete _

private theorem phys_trace (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (s : Option K)
    (x : Word n) : (physical b k s x).trace = 1 := by
  cases s with
  | none => exact trace_single_eq_same _ _
  | some v => exact effect_trace _ _

private theorem z_cross (v : K) (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (x y : Word n) :
    (physical b k none x * physical b k (some v) y).trace = 1 / dim n := by
  rw [physical, trace_single_mul, one_smul]
  exact congrArg (· / dim n) (amplitude_unit _ _ _)

private theorem phys_gram (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (s t : Option K)
    (x y : Word n) : (physical b k s x * physical b k t y).trace =
    if t=s then (if y=x then 1 else 0) else 1 / dim n := by
  classical
  cases s with
  | none =>
    cases t with
    | none =>
      simp only [physical, trace_single_mul, one_smul, single_apply, and_self, ite_true]
    | some v => simpa using z_cross v b k x y
  | some u =>
    cases t with
    | none =>
      rw [trace_mul_comm]
      simpa using z_cross u b k y x
    | some v =>
      by_cases h : v=u
      · subst v
        simpa [physical, @eq_comm _ x y] using same_gram (mask b k u) (fun i j => mask_symmetric b k i j u) x y
      · have dis (z : Word n) (hz : z ≠ 0) : row (mask b k u) z ≠ row (mask b k v) z :=
          fun e => h ((label_injective b k z hz e).symm)
        simpa [physical, h] using different_gram (mask b k u) (mask b k v)
          (fun i j => mask_symmetric b k i j u) (fun i j => mask_symmetric b k i j v) dis x y

private theorem trace_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix κ κ ℂ) : (M.submatrix e e).trace = M.trace :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The finite-field S/CZ/H circuits and the separate computational Z setting
realize the complete projector family on all 2^n computational coordinates. -/
def fieldFrame (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) : MubProjectors (2^n) where
  atom j x := (physical b k (settings b j) (words n x)).submatrix (words n) (words n)
  complete j := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv (words n) _ (fun t => physical b k (settings b j) t (words n x) (words n y))
      (fun _ => rfl), ← Matrix.sum_apply, phys_complete, Matrix.one_apply, Matrix.one_apply]
    simp
  atomTrace j x := by
    rw [trace_relabel, phys_trace]
  gram a x j y := by
    rw [submatrix_mul_equiv, trace_relabel, phys_gram]
    simp [dim]

/-- The same concrete family supplies the Hermitian-effects premise of the Born-law bounds. -/
theorem field_hermitian (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (j : Fin (2^n+1)) (x : Fin (2^n)) :
    ((fieldFrame b k).atom j x).conjTranspose = (fieldFrame b k).atom j x := by
  have hh (s : Option K) (z : Word n) : (physical b k s z).conjTranspose = physical b k s z := by
    cases s with
    | none => simp [physical, conjTranspose_single]
    | some v => exact effect_hermitian _ _
  exact congrArg (fun M : Matrix (Word n) (Word n) ℂ => M.submatrix (words n) (words n))
    (hh (settings b j) (words n x))

end QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement
