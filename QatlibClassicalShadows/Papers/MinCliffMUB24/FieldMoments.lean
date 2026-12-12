module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement
public import QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
import Mathlib.Tactic.Positivity

/-! # Born moments realized by the finite-field Clifford measurement

Combine the setting and output effects of Algorithm 1 with the exact uniform
Born-law moment bounds of Theorem 1 and Observation 1.
-/

public noncomputable section
set_option autoImplicit false

open Module Matrix
open Qatlib.Papers.MUBShadowWC23.UniformChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement
open QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMoments

variable {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- Measured field-circuit projectors have same-setting Kronecker overlaps
and trace overlap 1/2^n for any two distinct settings, including Z. -/
theorem field_gram (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (s t : Fin (2^n+1)) (x y : Fin (2^n)) :
    ((fieldFrame b k).atom s x * (fieldFrame b k).atom t y).trace =
      if t=s then (if y=x then 1 else 0) else 1 / (2:ℂ)^n := by
  simpa using (fieldFrame b k).gram s x t y

/-- The physically realized Born experiment satisfies Theorem 1's uniform second-moment bound. -/
theorem field_second_le (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (A state : Operator (2^n)) (hA : Aᴴ = A) (hAT : A.trace=0)
    (hT : state.trace=1) (hBorn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x) :
    (bornLaw (fieldFrame b k) state hT hBorn).expect
      (fun x => (((2:ℝ)^n+1)*overlap (fieldFrame b k) A x)^2) ≤
      ((2:ℝ)^n+1)*(A*A).trace.re := by
  simpa using born_second_le (fieldFrame b k) (by positivity) (field_hermitian b k)
    A state hA hAT hT hBorn

/-- Choosing the same physical outcome as state and target gives the exact
aligned-fidelity variance in Observation 1 for this synthesized ensemble. -/
theorem field_fidelity (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (t : Outcome (2^n)) :
    (atomLaw (fieldFrame b k) t).variance
      (fun x => ((2:ℝ)^n+1)*overlap (fieldFrame b k) (centeredAtom (fieldFrame b k) t) x) =
        (2:ℝ)^n*(1-1/(2:ℝ)^n)^2 := by
  simpa using aligned_fidelity_variance (fieldFrame b k) (by positivity) t

end QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMoments
