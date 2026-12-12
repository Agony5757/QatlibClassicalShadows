module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
import Mathlib.Tactic.Ring

/-! # Contracting three copies of a rank-one projector -/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract

variable {J S : Type} [Fintype J] [Fintype S]

/-- The Born quadratic prior to taking its real part. -/
def complexQuad (A : Matrix J J ℂ) (v : J → ℂ) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v)

/-- The wavefunction factor in the entry of a triple projector. -/
def tripleEntry (v : J → ℂ) (ket bra : Fin 3 → J) : ℂ :=
  (∏ k, v (ket k)) * ∏ k, (starRingEnd ℂ) (v (bra k))

private theorem expand_three (A : Fin 3 → Matrix J J ℂ) (v : J → ℂ) :
    (∏ k, complexQuad (A k) v) =
      ∑ ket : Fin 3 → J, ∑ bra : Fin 3 → J, (∏ k, A k (bra k) (ket k)) * tripleEntry v ket bra := by
  have entry (k : Fin 3) :
      complexQuad (A k) v = ∑ b : J × J, A k b.2 b.1 * (v b.1 * (starRingEnd ℂ) (v b.2)) := by
    rw [Fintype.sum_prod_type]
    simp only [complexQuad, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (starRingEnd ℂ) (v j) * (A k j i * v i) = _
    ring
  simp only [entry]
  rw [Fintype.prod_sum]
  let e : (Fin 3 → J × J) ≃ (Fin 3 → J) × (Fin 3 → J) :=
    { toFun := fun g => ((fun k => (g k).1), (fun k => (g k).2))
      invFun := fun u k => (u.1 k, u.2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ u : (Fin 3 → J) × (Fin 3 → J),
        ∏ k, A k (u.2 k) (u.1 k) * (v (u.1 k) * (starRingEnd ℂ) (v (u.2 k))) :=
      e.sum_comp (fun u =>
        ∏ k, A k (u.2 k) (u.1 k) * (v (u.1 k) * (starRingEnd ℂ) (v (u.2 k))))
    _ = _ := by simp only [Fintype.sum_prod_type, tripleEntry, Finset.prod_mul_distrib]

/-- Contracting a third projector moment with three matrices gives the mixed moment
of the three quadratic forms. -/
theorem contract_three (A : Fin 3 → Matrix J J ℂ) (φ : S → J → ℂ) :
    (∑ s : S, ∏ k, complexQuad (A k) (φ s)) / (Fintype.card S : ℂ) =
      ∑ ket : Fin 3 → J, ∑ bra : Fin 3 → J,
        (∏ k, A k (bra k) (ket k)) *
          ((∑ s : S, tripleEntry (φ s) ket bra) / (Fintype.card S : ℂ)) := by
  simp only [expand_three]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun ket _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bra _ => ?_
  let c : ℂ := ∏ k, A k (bra k) (ket k)
  let w (s : S) := tripleEntry (φ s) ket bra
  let d : ℂ := Fintype.card S
  change (∑ s, c * w s / d) = c * (∑ s, w s / d)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract
