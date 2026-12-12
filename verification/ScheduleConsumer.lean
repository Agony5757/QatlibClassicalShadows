module

import QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Matrix Finset
open QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
open QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout

namespace ScheduleConsumer

/-- Three wires permit at most three selected interactions and three occupied rounds. -/
theorem three_wire_budget (s : ComplexSeed (Fin 3)) :
    (∑ r, (roundEdges s.1 r).card) ≤ 3 ∧
      (univ.filter fun r => (roundEdges s.1 r).Nonempty).card ≤ 3 :=
  ⟨(cz_gate_bound s.1).trans (by decide), occupied_depth_le s.1⟩

/-- On two qubits each complex coefficient setting represents a distinct projector. -/
theorem two_wire_projectors :
    Nat.card (Set.range fun s : ComplexSeed (Fin 2) =>
      vecMulVec (complexPhaseVector s) (star (complexPhaseVector s))) = 32 := by
  rw [complex_projector_count]
  decide

/-- A measured two-wire label has a Born weight determined by the scheduled phase rows. -/
theorem two_wire_born (ρ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (target : ComplexSeed (Fin 2)) :
    (complexLabelLaw ρ hρ ht).prob target =
      ∑ p : Fin 2 → Bool, ∑ s : ComplexSeed (Fin 2),
        if foldComplex s p = target then ((scheduleMatrix s * ρ * (scheduleMatrix s)ᴴ) p p).re /
          (Fintype.card (ComplexSeed (Fin 2)) : ℝ) else 0 :=
  scheduled_born_law ρ hρ ht target

end ScheduleConsumer
