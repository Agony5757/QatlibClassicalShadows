/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BoydSSE24.MixedReadout
public import QatlibClassicalShadows.Papers.BoydSSE24.SpectralPair

/-!
# Exact source statements for the shadow subspace expansion readout

The two versioned statements of Boyd, Koczor and Cai (arXiv:2406.11533v1)
record the Section II A normalized mixed-state readout and the Appendix B
zero-time spectral-pair witness at their fixed paper locators. Each is
established by the corresponding proof in this paper's modules.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BoydSSE24.SourceStatements

open Qatlib.Papers.BoydSSE24.MixedReadout
open Qatlib.Papers.BoydSSE24.SpectralPair

/-- Section II A's normalized mixed-state expectation at nonzero overlap. -/
def MixedReadout : Prop :=
  ∀ {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    (ρ O : Matrix d d ℂ) (G : k → Matrix d d ℂ) (w : k → ℝ),
    weighted w (overlapEntry ρ G) ≠ 0 →
    (expandedState ρ (expansion G w)).trace = 1 ∧
    (O * expandedState ρ (expansion G w)).trace =
      weighted w (obsEntry ρ O G) / weighted w (overlapEntry ρ G)

/-- The registered Section II A statement holds by the verified finite readout. -/
theorem mixed_readout_exact : MixedReadout := by
  intro d k _ _ _ ρ O G w nonzero
  refine ⟨expanded_trace ρ (expansion G w) ?_, readout_ratio ρ O G w⟩
  rwa [trace_overlap]

/-- The Appendix B zero-time counterexample on the stated two-level witness. -/
def MissingPair : Prop :=
  exactZero = 49 / 50 ∧ printedZero = 37 / 50 ∧ exactZero - printedZero = 6 / 25

/-- The registered Appendix B statement is the verified pair witness. -/
theorem missing_pair_exact : MissingPair := missing_pair

end Qatlib.Papers.BoydSSE24.SourceStatements
