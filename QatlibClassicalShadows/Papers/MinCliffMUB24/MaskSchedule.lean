module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
public import QatlibClassicalShadows.Papers.MinCliffMUB24.HankelRounds
import Mathlib.Tactic.Ring

/-! # Computing and scheduling the Hankel mask

Equation (11) computes each anti-diagonal bit by a binary dot product
with the n-bit field label. Algorithm 1 uses that bit on all endpoint
pairs of the anti-diagonal and reserves the final time slot for H.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Module
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
open Qatlib.Papers.MinCliffMUB24.HankelRounds

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.MaskSchedule

variable {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- One binary dot product per anti-diagonal of the precomputed coefficient table. -/
def coefficient (b : Basis (Fin n) (ZMod 2) K) (a : K) (k : Fin n)
    (label : Fin n → ZMod 2) (r : Fin (2*n-1)) : ZMod 2 :=
  ∑ l, label l * b.coord k (b l * a^r.val)

/-- The active anti-diagonal bit of Algorithm 1 agrees with the synthesized field tableau. -/
theorem selected_gate (b : Basis (Fin n) (ZMod 2) K) (a : K)
    (hb : ∀ i : Fin n, b i = a^(i:ℕ)) (k : Fin n) (v : K) (g : PhaseGate n) :
    coefficient b a k (b.equivFun v) ⟨moduleIndex g, module_index_bound g⟩ =
      mask b k v g.low g.high := by
  rw [power_mask_entry b a hb]
  unfold coefficient moduleIndex
  calc
    _ = b.coord k ((∑ l, b.repr v l • b l) * a^(g.low.val+g.high.val)) := by
      symm
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
      rfl
    _ = _ := by rw [b.sum_repr]

/-- The table has n(2n-1) binary products per non-Z label in the direct dot-product algorithm. -/
theorem table_cost (n : ℕ) : Fintype.card (Fin (2*n-1) × Fin n) = (2*n-1)*n := by simp

/-- Sampling one n-bit word labels the non-Z settings without repetition. -/
def labelSettings (b : Basis (Fin n) (ZMod 2) K) : (Fin n → ZMod 2) ≃ K := b.equivFun.symm.toEquiv

/-- Under all-to-all connectivity, two selected phase gates in the same round
sharing a wire must be the same gate. All these rounds precede the H slot. -/
theorem schedule_bound [NeZero n] (g h : PhaseGate n) (wire : Fin n)
    (same : phaseRound g = phaseRound h) (hg : touches g wire) (hh : touches h wire) :
    g = h ∧ (phaseRound g).castSucc < Fin.last n :=
  ⟨phase_round_conflict g h wire same hg hh, phase_before_hadamard g⟩

end QatlibClassicalShadows.Papers.MinCliffMUB24.MaskSchedule
