/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Inverting conditional photon loss at fixed settings

[Ren et al., §V, Eqs. (15)–(16)](https://arxiv.org/pdf/2308.08755v2#page=7).
Each retained outcome is weighted by the product of its component survival probabilities.
Dividing by those weights and renormalizing recovers the population law conditional on
the selected setting. This file also distinguishes the population identity from the
expectation of the empirical ratio.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.MetaSurfRM23.PhotonLoss

open scoped BigOperators

set_option autoImplicit false

/-- The observed population probability after retaining only surviving trials. -/
def detected {B : Type*} [Fintype B] (p survive : B → ℝ) (b : B) : ℝ :=
  (p b * survive b) / ∑ c, p c * survive c

/-- Correct the detected frequencies by inverse survival followed by normalization. -/
def correctPort {B : Type*} [Fintype B] (q survive : B → ℝ) (b : B) : ℝ :=
  (q b / survive b) / ∑ c, q c / survive c

/-- Joint survival when losses are independent on the measurement ports. -/
def tapeSurvival {n : ℕ} (s : Fin n → Bool → ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i, s i (b i)

/-- The paper's normalized inverse exactly recovers a nonempty detected population. -/
theorem population {B : Type*} [Fintype B] (p survive : B → ℝ)
    (norm : ∑ b, p b = 1) (hs : ∀ b, survive b ≠ 0)
    (mass : (∑ c, p c * survive c) ≠ 0) (b : B) :
    correctPort (detected p survive) survive b = p b := by
  let z := ∑ c, p c * survive c
  have nz : z ≠ 0 := mass
  have divided (c : B) : detected p survive c / survive c = p c / z := by
    unfold detected
    change (p c * survive c / z) / survive c = p c / z
    field_simp [hs c, nz]
  unfold correctPort
  simp only [divided, ← Finset.sum_div, norm]
  field_simp [nz]

/-- With nonnegative probabilities of total one and positive survival, detections have
positive mass. -/
theorem detected_mass {B : Type*} [Fintype B] (p survive : B → ℝ)
    (prob : ∀ b, 0 ≤ p b) (norm : ∑ b, p b = 1)
    (positive : ∀ b, 0 < survive b) :
    0 < ∑ c, p c * survive c := by
  by_contra! nonpos
  have nonneg (b : B) (_ : b ∈ Finset.univ) : 0 ≤ p b * survive b :=
    mul_nonneg (prob b) (positive b).le
  have zero : (∑ c, p c * survive c) = 0 := le_antisymm nonpos (Finset.sum_nonneg nonneg)
  have product0 := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero
  have vanish (b : B) : p b = 0 :=
    (mul_eq_zero.mp (product0 b (Finset.mem_univ b))).resolve_right (ne_of_gt (positive b))
  simp only [vanish, Finset.sum_const_zero, zero_ne_one] at norm

/-- The fixed-setting identity covers arbitrary finite bit strings with independent positive
component survivals. -/
theorem recover_tape {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (s : Fin n → Bool → ℝ) (prob : ∀ b, 0 ≤ p b) (norm : ∑ b, p b = 1)
    (positive : ∀ i bit, 0 < s i bit) (b : Fin n → Bool) :
    correctPort (detected p (tapeSurvival s)) (tapeSurvival s) b = p b := by
  have hs (c : Fin n → Bool) : 0 < tapeSurvival s c :=
    Finset.prod_pos fun i _ => positive i (c i)
  exact population p _ norm (fun c => ne_of_gt (hs c))
    (ne_of_gt (detected_mass p _ prob norm hs)) b

/-- The population correction at every fixed setting, with positive component survivals. -/
def LossRecovery : Prop :=
  ∀ (n : ℕ) (p : (Fin n → Bool) → ℝ) (s : Fin n → Bool → ℝ),
    (∀ b, 0 ≤ p b) → (∑ b, p b = 1) → (∀ i bit, 0 < s i bit) →
      ∀ b, correctPort (detected p (tapeSurvival s)) (tapeSurvival s) b = p b

/-- The normalized inverse recovers the ideal bit-string law from its detected population. -/
theorem loss_recovery : LossRecovery := by
  intro n p s prob norm positive b
  exact recover_tape p s prob norm positive b

/-- An empirical histogram for precisely one detected port. -/
def oneRecord (observed b : Fin 2) : ℝ := if observed = b then 1 else 0

/-- When only one port is observed, the normalized inverse leaves the empirical
histogram unchanged. -/
theorem one_record (survive : Fin 2 → ℝ) (hs : ∀ b, survive b ≠ 0) (observed b : Fin 2) :
    correctPort (oneRecord observed) survive b = oneRecord observed b := by
  fin_cases observed <;> fin_cases b <;>
    simp [correctPort, oneRecord, Fin.sum_univ_two, hs]

/-- Equal ideal port probabilities and survivals one and one third give a one-record
inverse estimate with mean three quarters for the first port. -/
theorem one_bias :
    let p : Fin 2 → ℝ := fun _ => 1 / 2
    let s : Fin 2 → ℝ := fun b => if b = 0 then 1 else 1 / 3
    correctPort (detected p s) s 0 = p 0 ∧
      (∑ b, detected p s b * correctPort (oneRecord b) s 0) = 3 / 4 ∧
      (3 / 4 : ℝ) ≠ p 0 := by
  dsimp
  norm_num [correctPort, detected, oneRecord, Fin.sum_univ_two]

end Qatlib.Papers.MetaSurfRM23.PhotonLoss
