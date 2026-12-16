/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import QatlibClassicalShadows.Papers.ClassShadows20.LowerBound.LocalShotPauliMomentDefs

@[expose] public section

/-!
# Local Pauli shot moment contract

`LocalShotPauliMomentSubgoal` specifies the first and second moments of product-measurement shot
values on a positive-weight Pauli code. Its ensemble premises require unitary rotations on the
probability support, an exact first moment, and a second-moment identity for Hermitian test
operators.

These constructions support the treatment in [HuangKuengPreskill2020].

## Main statements

* `LocalShotPauliMomentSubgoal`: states the shot mean and second-moment bound under explicit
  ensemble assumptions.

## References

* [Huang et al., 2020][HuangKuengPreskill2020]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.ShadowModels.ShadowChannel

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.ClassShadows20.LowerBound

open Matrix
open scoped Classical BigOperators

/-- The proposition asserting shot mean `w` and second moment at most `w² * (1 + 9ε² / 3^k)` for
the specified local Pauli codes and ensembles. Its second-moment premise is restricted to
Hermitian test operators. -/
def LocalShotPauliMomentSubgoal : Prop :=
  ∀ (n k : ℕ) (J : Type) [Fintype J] [DecidableEq J]
    (κ : FinDist J) (Uf : J → Operator 2)
    (_hκU : ∀ j, 0 < κ.prob j → Uf j ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (_hκ1 : ∀ Pp : Operator 2, IsPureDensityOperator Pp → ∀ A : Operator 2,
      ∑ j, κ.prob j * (Matrix.trace (A * (Uf j)ᴴ * Pp * Uf j)).re =
        (Matrix.trace A).re / 2)
    (_hκ2 : ∀ Pp : Operator 2, IsPureDensityOperator Pp → ∀ A B : Operator 2,
      A.IsHermitian → B.IsHermitian →
      ∑ j, κ.prob j * (Matrix.trace (A * (Uf j)ᴴ * Pp * Uf j)).re *
          (Matrix.trace (B * (Uf j)ᴴ * Pp * Uf j)).re =
        ((Matrix.trace A).re * (Matrix.trace B).re +
          (Matrix.trace (A * B)).re) / 6)
    (w : ℝ) (_hw : 0 ≤ w)
    (ψ : Fin n → Operator 2) (_hψ : ∀ j, IsPureDensityOperator (ψ j))
    (a : Fin n → Option (Fin 3))
    (_hk : 1 ≤ k) (_hS : tensorPauliWeight a = k)
    (ε : ℝ) (_hε : 0 < ε) (_hε1 : 3 * ε ≤ 1),
    (∑ uw : Fin n → J, (∏ j, κ.prob (uw j)) *
        localShotValue Uf w ψ uw (theorem6CodeState n ε a) = w)
    ∧ (∑ uw : Fin n → J, (∏ j, κ.prob (uw j)) *
        (localShotValue Uf w ψ uw (theorem6CodeState n ε a)) ^ 2 ≤
      w ^ 2 * (1 + 9 * ε ^ 2 / (3 ^ k : ℝ)))

end Qatlib.Papers.ClassShadows20.LowerBound
