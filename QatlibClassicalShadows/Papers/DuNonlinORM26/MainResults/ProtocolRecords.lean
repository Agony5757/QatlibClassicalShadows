/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.DuNonlinORM26.MainResults.BlockBorn
public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.FrameMeans
public import QatlibClassicalShadows.Papers.ThriftyShadow22.MainResults.GroupedShots

/-!
# One conditional score and exact copy counts for Protocol 1

Du et al., arXiv:2505.09206v2, Protocol 1 and Eq. (B6). The inner
conditional score is a one-shot weighted observable for the physical
POVM. Batches retain every outcome, including outcomes whose pair
score vanishes, and the shot count charges every single-copy preparation.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DuNonlinORM26.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ThriftyShadow22.MainResults
open Qatlib.Papers.LocalDualKor26.MainResults.FrameMeans

/-- After fixing the first record, the second conditional physical shot has the trace
of the corresponding weighted effect operator. -/
theorem second_shot_score_mean {S : Type} {p q : ℕ}
    (U : S → Operator p) (V : S → Operator q)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin p) ℂ) (hV : ∀ s, V s ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (ρ : BlockOp p q) (hρ : IsDensityOperator (register ρ)) (s : S) (a : Fin (p+q)) :
    let score := fun b : Fin (p+q) => blockScore (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
    let W := fun t => register (blockSetting U V t)
    (blockBornLaw U V hU hV ρ hρ s).expect score =
      (Matrix.trace (weightedEffect (rotatedBasisPOVM W (register_block_unitary U V hU hV) s)
        score * register ρ)).re := by
  exact born_score_mean _ _ hρ _

/-- Protocol 1 uses `T * NU` setting draws and exactly `T * NU * NM` fresh state copies
when each setting is used for `NM` observations. This counts the actual retained record. -/
theorem orm_run_counts {S X : Type} (T NU NM : ℕ) (hNM : 0 < NM) (draw : ℕ → ℕ → S)
    (read : ℕ → ℕ → S → ℕ → X) :
    let run := groupedShots T NU (NM-1) draw read
    run.flatten.length = T * NU ∧ shotCount run = T * NU * NM := by
  obtain ⟨_, _, settings, shots, _⟩ := grouped_shots_accounting T NU (NM-1) 1 draw read
  exact ⟨settings, shots.trans (congrArg (T * NU * ·) (Nat.sub_add_cancel hNM))⟩

end Qatlib.Papers.DuNonlinORM26.MainResults
