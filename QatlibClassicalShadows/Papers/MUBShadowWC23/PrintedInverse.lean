/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MUBShadowWC23.BiasedChannel
public import QatlibClassicalShadows.Papers.MUBShadowWC23.PauliExample
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The outcome sum in the printed biased inverse

Equation (10) of [MUBShadowWC23] uses one outcome term in a formula
stated for any operator. Equation (A14) uses the complete sum. The
maximally mixed qubit is fixed by the weighted measurement channel.
With bias one, the literal single-outcome expression fails to recover it.
-/

namespace Qatlib.Papers.MUBShadowWC23.PrintedInverse

open UniformChannel PauliExample BiasedChannel
open Matrix
open scoped BigOperators

/-- The literal Eq. (10) with one selected favored-basis outcome. -/
noncomputable def literalInverse {d : ℕ} (frame : MubProjectors d) (basis : Fin (d + 1))
    (outcome : Fin d) (bias : ℂ) (input : Operator d) : Operator d :=
  ((d : ℂ) + 1 + bias) • (input - (bias / (1 + bias)) • outcomeMap (frame.atom basis outcome) input) -
    (input.trace / (1 + bias)) • 1

/-- On an outcome of the favored basis the single term equals the full basis contribution. -/
theorem literal_on_favored_atom {d : ℕ} (frame : MubProjectors d) (basis : Fin (d + 1))
    (outcome : Fin d) (bias : ℂ) :
    literalInverse frame basis outcome bias (frame.atom basis outcome) =
      biasedInverse frame basis bias (frame.atom basis outcome) := by
  have hdiag : outcomeMap (frame.atom basis outcome) (frame.atom basis outcome) =
      frame.atom basis outcome := by
    change (frame.atom basis outcome * frame.atom basis outcome).trace •
      frame.atom basis outcome = frame.atom basis outcome
    rw [frame.gram]
    simp
  rw [literalInverse, biasedInverse, hdiag, same_basis_atom]

/-- The actual biased channel at unit bias leaves the maximally mixed qubit fixed. -/
theorem qubit_forward_fixed : biasedChannel qubitFrame 0 1 maximallyMixed = maximallyMixed := by
  have hfixed (basis : Fin 3) :
      basisMap qubitFrame basis maximallyMixed = maximallyMixed := by
    rw [maximallyMixed, map_smul, basis_map_one]
  have hsum : (∑ basis : Fin 3, basisMap qubitFrame basis maximallyMixed) =
      (3 : ℂ) • maximallyMixed := by
    calc
      _ = ∑ _basis : Fin 3, maximallyMixed := Finset.sum_congr rfl (fun basis _ => hfixed basis)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
        norm_num
  rw [biasedChannel, numerator, LinearMap.sum_apply, hsum, hfixed, ← add_smul, smul_smul]
  norm_num

/-- The literal inverse sends the second diagonal entry from one half to three halves. -/
theorem printed_inverse_entry :
    literalInverse qubitFrame 0 0 1 (biasedChannel qubitFrame 0 1 maximallyMixed) 1 1 = (3 / 2 : ℂ) := by
  rw [qubit_forward_fixed]
  apply Complex.ext <;>
    norm_num [literalInverse, outcomeMap, LinearMap.coe_mk, AddHom.coe_mk, qubitFrame,
      pauliAtom, pauliAxis, maximallyMixed, Matrix.one_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_succ, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]

/-- Eq. (10) cannot be a left inverse under the literal single-outcome reading. -/
theorem printed_inverse_not_left :
    literalInverse qubitFrame 0 0 1 (biasedChannel qubitFrame 0 1 maximallyMixed) ≠
      maximallyMixed := by
  intro h
  have hentry := congrArg (fun input : Operator 2 => input 1 1) h
  change literalInverse qubitFrame 0 0 1 (biasedChannel qubitFrame 0 1 maximallyMixed) 1 1 =
    maximallyMixed 1 1 at hentry
  rw [printed_inverse_entry] at hentry
  have hre := congrArg Complex.re hentry
  norm_num [maximallyMixed, Matrix.one_apply, Complex.mul_re] at hre

end Qatlib.Papers.MUBShadowWC23.PrintedInverse
