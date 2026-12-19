/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AllPairsShad23.SwapSpectra

/-!
# The three-gate All-Pairs realization and the pairing-fraction erratum

Main text Eq. (15) of [AllPairsShad23] (`arXiv:2311.09291v2`) replaces the
number-conserving Haar ensemble by three explicit gates.  We compute their
unitary matrices and occupation-one measurement channels exactly.  We also
pinpoint the extra inverse pairing fraction in supplement Eq. (47): the full
pairing expectation carries one factor `f`, so the transition moment scales as
`1/f`, in agreement with Eq. (48), rather than as the printed `1/f²`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

namespace Qatlib.Papers.AllPairsShad23.PairGatesAndNorm

open Matrix
open scoped BigOperators
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Papers.AllPairsShad23.PairSector
open Qatlib.Papers.AllPairsShad23.SwapSpectra

/-- The three explicit occupation-one gate matrices: identity, `√iSWAP`, and
`√iSWAP × (S ⊗ I)`, in the basis `|01⟩, |10⟩`. -/
noncomputable def activeU (g : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if g = 0 then 1
  else if g = 1 then
    (1 / (Real.sqrt 2 : ℂ)) • !![1, Complex.I; Complex.I, 1]
  else
    (1 / (Real.sqrt 2 : ℂ)) • !![1, -1; Complex.I, Complex.I]

/-- Each explicit gate is unitary on the occupation-one block. -/
theorem activeU_unitary (g : Fin 3) :
    (activeU g)ᴴ * activeU g = 1 := by
  have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases g <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
      simp [activeU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_two, Complex.conj_I, Complex.conj_ofReal]
  all_goals try field_simp [hrt]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq, hsq]

/-- Projector for one computational occupation outcome after an active-block gate. -/
noncomputable def activeEffect (U : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Uᴴ * (if b then !![0, 0; 0, 1] else !![1, 0; 0, 0]) * U

/-- Measurement pinching associated with one explicit active-block gate. -/
noncomputable def activePinch (U : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ b : Bool, activeEffect U b * ρ * activeEffect U b

/-- The Pauli basis reproduced by each of the three explicit gates. -/
def gateBasis (g : Fin 3) : Fin 3 :=
  if g = 0 then 2 else if g = 1 then 1 else 0

/-- Exact gate-by-gate identification of the three measurement pinches with the X/Y/Z
Pauli pinches. -/
theorem activePinch_gate (g : Fin 3) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    activePinch (activeU g) ρ = pinch (gateBasis g) ρ := by
  have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc
      (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq]; norm_num
  fin_cases g <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
      simp [activePinch, activeEffect, activeU, gateBasis, pinch, PauliProjector,
        pauliMatrix, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        Complex.conj_I, Complex.conj_ofReal]
  all_goals try field_simp [hrt]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq, hsq4]
  all_goals ring

/-- Uniform measurement channel of the explicit three-gate ensemble. -/
noncomputable def simpleChannel (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 3 : ℂ) • ∑ g : Fin 3, activePinch (activeU g) ρ

/-- Eq. (15): the three explicit gates realize the same occupation-one channel as the
full number-conserving unitary ensemble. -/
theorem simpleChannel_eq_channel (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    simpleChannel ρ = channel ρ := by
  unfold simpleChannel channel
  simp_rw [activePinch_gate]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp [gateBasis, add_comm, add_assoc]

/-- The three-gate action on all three occupation sectors.  The scalar sectors are
unchanged because number-conserving gates contribute only phases there. -/
noncomputable def simpleSectors (vacuum : ℂ) (active : Matrix (Fin 2) (Fin 2) ℂ)
    (filled : ℂ) : ℂ × Matrix (Fin 2) (Fin 2) ℂ × ℂ :=
  (vacuum, simpleChannel active, filled)

/-- Eq. (15) in the complete `m = 0, 1, 2` sector decomposition. -/
theorem simpleSectors_eq_sectors (vacuum : ℂ) (active : Matrix (Fin 2) (Fin 2) ℂ)
    (filled : ℂ) : simpleSectors vacuum active filled = sectors vacuum active filled := by
  simp [simpleSectors, sectors, simpleChannel_eq_channel]

/-- The occupation witness used in Eq. (49) has transition moment `3/2`. -/
theorem transitionMoment_occupation :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    transitionMoment ρ = 3 / 2 := by
  intro ρ
  exact occupation_witness.1

/-- **Erratum `e001` (supplement Eq. (47), PDF p. 13)**: at four sites with one
creation--annihilation pair, the realized pairing fraction is `f = 1/3`.  The
full-pairing transition moment is `9/2`, whereas the printed `1/f²` scaling gives
`27/2`.  The `1/f` scaling used in Eq. (48) is the correct one; the final bound is
unaffected by this intermediate normalization defect. -/
theorem erratum_e001_eq47_extra_pairing_fraction :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let f : ℝ := pairingFraction 4 1
    f = 1 / 3 ∧
      (1 / f) * transitionMoment ρ = 9 / 2 ∧
      (1 / f ^ 2) * transitionMoment ρ = 27 / 2 ∧
      (1 / f) * transitionMoment ρ ≠ (1 / f ^ 2) * transitionMoment ρ := by
  intro ρ f
  have hf : f = 1 / 3 := by
    have h4 : Even 4 := by decide
    norm_num [f, pairingFraction, pairCount, h4]
  have hm : transitionMoment ρ = 3 / 2 := occupation_witness.1
  rw [hf, hm]
  norm_num

end Qatlib.Papers.AllPairsShad23.PairGatesAndNorm
