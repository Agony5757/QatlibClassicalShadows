/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.TimeAvgShad22.SpectralAverage

/-!
# Exact source statements for the time-averaged shadow paper

[TimeAvgShad22], Sec. II, Eq. (1)
([arXiv:2211.01259v3](https://arxiv.org/abs/2211.01259v3)). The statement records the
entrywise content of the equation at its fixed paper locator: for every energy assignment
and every initial ket, the continuously time-averaged density entry in the energy basis
converges to the equilibrium entry that keeps each degenerate block exactly and removes
all coherences between different blocks.

## Main statements

* `SpectralAverageLimit`: the full versioned proposition for Eq. (1).
* `spectral_average_limit_exact`: the paper module establishes the entire proposition.

## References

* [Gyawali et al., 2023][TimeAvgShad22]
-/

public section

set_option autoImplicit false
open Filter Topology

namespace Qatlib.Papers.TimeAvgShad22.SourceStatements

open Qatlib.Papers.TimeAvgShad22.SpectralAverage

/-- Entrywise Eq. (1) of the source: for every energy assignment, initial ket and index
pair, the normalized continuous time average of the evolving density entry tends to the
equilibrium entry `ωᵢⱼ`, which keeps the initial coherence exactly inside one degenerate
energy block and vanishes between different blocks. -/
def SpectralAverageLimit : Prop :=
  ∀ {ι : Type*} (E : ι → ℝ) (c : ι → ℂ) (i j : ι),
    Tendsto (fun T : ℝ => timeAveragedEntry E c T i j) atTop (𝓝 (blockEntry E c i j))

/-- The paper proof module establishes the entire versioned proposition of Eq. (1). -/
theorem spectral_average_limit_exact : SpectralAverageLimit :=
  fun {_} E c i j => densityEntry_limit E c i j

end Qatlib.Papers.TimeAvgShad22.SourceStatements
