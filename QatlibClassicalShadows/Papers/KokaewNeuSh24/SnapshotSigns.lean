/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sign of a Pauli snapshot

The calculation before Eq. (4) of the fixed v3 manuscript first gives a signed
Pauli expansion. In its last line a ket phase replaces the sign. The one-qubit
record analyzed here isolates what that step does to the measured matrix.
-/

public section

open Qatlib.Concepts.ChannelTheory.Stinespring

set_option autoImplicit false

namespace Qatlib.Papers.KokaewNeuSh24.SnapshotSigns

/-- The rank-one operator of a ket, with complex conjugation on the bra. -/
noncomputable def ketbra (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- Multiplication of a ket by a phase leaves its rank-one operator unchanged. -/
theorem ketbra_phase (z : ℂ) (v : Fin 2 → ℂ) (hz : z * star z = 1) :
    ketbra (fun i => z * v i) = ketbra v := by
  ext i j
  change z * v i * star (z * v j) = v i * star (v j)
  rw [star_mul]
  calc
    z * v i * (star (v j) * star z) = (z * star z) * (v i * star (v j)) := by ring
    _ = _ := by rw [hz, one_mul]

/-- The two computational basis kets reconstruct the identity. -/
theorem ketbra_basis_sum : ketbra ![1, 0] + ketbra ![0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ketbra, Matrix.one_apply]

/-- The positive-polarity Pauli Z snapshot has the signed decomposition from the source. -/
theorem signed_decomposition :
    PauliShadow true 2 = 3 • PauliProjector 2 true - (ketbra ![1, 0] + ketbra ![0, 1]) := by
  simp only [ketbra_basis_sum, PauliShadow]

/-- The printed positive-sum operator for the record with first basis ket selected. -/
noncomputable def phasedSum : Matrix (Fin 2) (Fin 2) ℂ :=
  3 • PauliProjector 2 true +
    (ketbra (fun i => Complex.I * (![1, 0] : Fin 2 → ℂ) i) +
     ketbra (fun i => Complex.I * (![0, 1] : Fin 2 → ℂ) i))

/-- The printed phase step adds the identity for this record. -/
theorem phased_sum_eq : phasedSum = 3 • PauliProjector 2 true + 1 := by
  have unitPhase : Complex.I * star Complex.I = 1 := by
    simp [Complex.conj_I, Complex.I_mul_I]
  rw [phasedSum, ketbra_phase _ _ unitPhase, ketbra_phase _ _ unitPhase, ketbra_basis_sum]

private theorem zPlusOrthogonal : PauliProjector 2 true 1 1 = 0 := by
  norm_num [PauliProjector, pauliMatrix, pauliZ, Matrix.smul_apply, Matrix.one_apply]

/-- The genuine snapshot has value −1 at the orthogonal computational ket. -/
theorem orthogonal_signed : PauliShadow true 2 1 1 = -1 := by
  rw [PauliShadow, Matrix.sub_apply, Matrix.smul_apply, zPlusOrthogonal, smul_zero]
  norm_num [Matrix.one_apply]

/-- The printed phased positive sum has value +1 at the same ket. -/
theorem orthogonal_phased : phasedSum 1 1 = 1 := by
  rw [phased_sum_eq, Matrix.add_apply, Matrix.smul_apply, zPlusOrthogonal, smul_zero]
  norm_num [Matrix.one_apply]

/-- The signed Pauli snapshot cannot equal the printed positive sum. -/
theorem printed_snapshot_ne : PauliShadow true 2 ≠ phasedSum := by
  intro equation
  have diagonal := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) equation
  rw [orthogonal_signed, orthogonal_phased] at diagonal
  norm_num at diagonal

end Qatlib.Papers.KokaewNeuSh24.SnapshotSigns
