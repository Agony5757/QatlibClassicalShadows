/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator

/-!
# Occupation-one measurements in the All-Pairs protocol

On the basis `|01⟩, |10⟩`, the uniformly chosen X, Y and Z bases realize the
pair channel of Eq. (7) in [HearthFlynnChandranLaumann2024]. The two other
occupation sectors remain one-dimensional. This file treats one matched pair.
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Concepts.ChannelTheory.Stinespring

set_option autoImplicit false

namespace Qatlib.Papers.AllPairsShad23.PairSector

/-- Pinching in a chosen basis acts by the sum of the two measured blocks. -/
noncomputable def pinch (a : Fin 3) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ b : Bool, PauliProjector a b * ρ * PauliProjector a b

/-- The three actual measurement bases chosen with equal probability. -/
noncomputable def channel (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 3 : ℂ) • ∑ a : Fin 3, pinch a ρ

/-- Equation (7) on the occupation-one block, without normalizing that block separately. -/
theorem channel_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    channel ρ = (1 / 3 : ℂ) • (ρ + Matrix.trace ρ • 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [channel, pinch, Fin.sum_univ_three, sum_bool, Matrix.mul_apply,
      Matrix.trace_fin_two, Fin.sum_univ_two, PauliProjector, pauliMatrix, pauliX, pauliY,
      pauliZ, Matrix.one_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    ring

/-- The three occupation blocks, with endpoints corresponding to zero and two particles. -/
noncomputable def sectors (vacuum : ℂ) (active : Matrix (Fin 2) (Fin 2) ℂ)
    (filled : ℂ) : ℂ × Matrix (Fin 2) (Fin 2) ℂ × ℂ :=
  (vacuum, channel active, filled)

/-- Equation (7) for a single pair in the given block decomposition. -/
theorem sectors_eq (vacuum : ℂ) (active : Matrix (Fin 2) (Fin 2) ℂ) (filled : ℂ) :
    sectors vacuum active filled =
      (vacuum, (1 / 3 : ℂ) • (active + Matrix.trace active • 1), filled) := by
  simp [sectors, channel_eq]

/-- Equation (49)'s squared score for the transition between the two occupation-one states. -/
noncomputable def transitionSquare (a : Fin 3) (b : Bool) : ℝ :=
  Complex.normSq (3 * PauliProjector a b 1 0)

/-- The two complementary outcomes have the same squared transition score in each basis. -/
theorem transitionSquare_eq (a : Fin 3) (b : Bool) :
    transitionSquare a b = if a = 2 then 0 else 9 / 4 := by
  fin_cases a <;> cases b <;>
    norm_num [transitionSquare, PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ,
      Matrix.one_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_re,
      Complex.div_im]

/-- The Born-weighted mean of the squared transition score over three bases. -/
noncomputable def transitionMoment (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 / 3) * ∑ a : Fin 3, ∑ b : Bool,
    (Matrix.trace (PauliProjector a b * ρ)).re * transitionSquare a b

/-- The diagonal sum of the occupation-one block gives the squared-score mean. -/
theorem transitionMoment_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    transitionMoment ρ = (3 / 2) * (Matrix.trace ρ).re := by
  have birth (a : Fin 3) :
      (∑ b : Bool, (Matrix.trace (PauliProjector a b * ρ)).re) = (Matrix.trace ρ).re := by
    rw [sum_bool, ← Complex.add_re, ← Matrix.trace_add, ← add_mul,
      ← sum_bool (fun b => PauliProjector a b), pauliProjector_sum, one_mul]
  unfold transitionMoment
  simp only [transitionSquare_eq, ← Finset.sum_mul, birth]
  simp [Fin.sum_univ_three]
  ring

/-- The physical input `|01⟩` has moment `3/2` but zero printed off-diagonal expression. -/
theorem occupation_witness :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    transitionMoment ρ = 3 / 2 ∧
      (3 / 2 : ℝ) * (ρ 0 1 + ρ 1 0).re = 0 := by
  norm_num [transitionMoment_eq, Matrix.trace_fin_two]

end Qatlib.Papers.AllPairsShad23.PairSector
