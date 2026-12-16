/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ClassShadows20.MainTheorem.GlobalShadowEffectiveDefs

@[expose] public section

/-!
# General samplers and computational basis packing

`generalSampler` packages a positive member count and a sufficient fair-bit count as a
`MemberSampler`. `basisPackingFamily` uses the computational basis as a finite state family with
separation parameter `sqrt 2`. The distance lemmas compute the exact Euclidean distance between
distinct basis states.

These constructions support the treatment in [HuangKuengPreskill2020].

## Main statements

* `generalSampler`: constructs the finite-member sampler data.
* `basis_distance`: computes the distance between distinct computational basis states.

## References

* [Huang et al., 2020][HuangKuengPreskill2020]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ClassShadows20.LowerBound
open Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Concepts.CopyEvolution.Discriminate

namespace Qatlib.Papers.ClassShadows20.MainTheorem

open Qatlib
open Qatlib.Papers.ClassShadows20.MainTheorem

/-- The `MemberSampler` with `m` members and `b` fair bits, using the supplied positivity and
capacity proofs. -/
def generalSampler (m b : ℕ) (hm : 0 < m) (hb : m ≤ 2 ^ b) : MemberSampler where
  size := m
  fairBits := b
  size_pos := hm
  size_le := hb

/-- The family of all `d` computational basis states with proposed separation `sqrt 2`. -/
noncomputable def basisPackingFamily (d : ℕ) : PackingFamily d where
  size := d
  points := fun i => Qatlib.Foundations.PureStateMath.Ket i
  sep := Real.sqrt 2

/-- The squared Euclidean distance between two distinct computational basis states is two. -/
theorem basis_distance_sq (d : ℕ) (i j : Fin d) (h : i ≠ j) :
    (‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ : ℝ) ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [toEuclidean_fromVec_apply]
  have hcoord : ∀ k : Fin d,
      ‖(Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j) k‖ ^ 2 =
        ((if k = i then (1 : ℝ) else 0) + if k = j then (1 : ℝ) else 0) := by
    intro k
    by_cases hki : k = i
    · by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) h
      · simp [Qatlib.Foundations.PureStateMath.Ket, hki,  h]
    · by_cases hkj : k = j
      · simp [Qatlib.Foundations.PureStateMath.Ket,  hkj, Ne.symm h]
      · simp [Qatlib.Foundations.PureStateMath.Ket, hki, hkj]
  rw [Finset.sum_congr rfl (fun k _ => hcoord k)]
  have hone : (∑ k : Fin d, (if k = i then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp [])]
    simp
  have htwo : (∑ k : Fin d, (if k = j then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp [])]
    simp
  rw [Finset.sum_add_distrib, hone, htwo]
  norm_num

/-- The Euclidean distance between two distinct computational basis states is `sqrt 2`. -/
theorem basis_distance (d : ℕ) (i j : Fin d) (h : i ≠ j) :
    ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ = Real.sqrt 2 := by
  have hsq := basis_distance_sq d i j h
  have hnn : 0 ≤ ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ :=
    norm_nonneg _
  have hle : ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖
      ≤ Real.sqrt 2 := by
    have hsq' : (‖toEuclidean_fromVec
        (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ : ℝ) ^ 2 ≤ 2 := by
      rw [hsq]
    exact (Real.le_sqrt (x := ‖toEuclidean_fromVec
      (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖) (y := 2) hnn (by norm_num)).2 hsq'
  have hge : Real.sqrt 2
      ≤ ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ := by
    have hsq' : (Real.sqrt 2 : ℝ) ^ 2 ≤ ‖toEuclidean_fromVec
        (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ ^ 2 := by
      rw [hsq]
      norm_num
    have h1 : Real.sqrt 2 ≤ Real.sqrt (‖toEuclidean_fromVec
        (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ ^ 2) :=
      (Real.le_sqrt (x := Real.sqrt 2)
        (y := ‖toEuclidean_fromVec
          (Qatlib.Foundations.PureStateMath.Ket i - Qatlib.Foundations.PureStateMath.Ket j)‖ ^ 2)
        (by positivity) (by positivity)).2 hsq'
    rw [Real.sqrt_sq hnn] at h1
    exact h1
  exact hle.antisymm hge

end Qatlib.Papers.ClassShadows20.MainTheorem
