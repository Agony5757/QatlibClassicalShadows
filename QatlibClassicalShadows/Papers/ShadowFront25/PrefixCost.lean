/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-! # Prefix costs of matching Pauli measurement axes

The search in the printed expectation-value routine stops at the first mismatch.
Arithmetic already spent on a matched prefix is still counted.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.ShadowFront25.PrefixCost

/-- Count the matched axes processed before the first mismatch. -/
def prefixMultiplications : List Bool → Nat
  | true :: rest => 1 + prefixMultiplications rest
  | _ => 0

/-- Include the one addition executed when the whole measurement setting axisMatches. -/
def printedArithmetic (axisMatches : List Bool) : Nat :=
  prefixMultiplications axisMatches + if axisMatches.all id then 1 else 0

/-- The count used by the displayed analysis charges arithmetic only for a complete match. -/
def completeMatchArithmetic (axisMatches : List Bool) : Nat :=
  if axisMatches.all id then axisMatches.length + 1 else 0

/-- Independent uniform settings at two prescribed Pauli positions give nine ordered settings. -/
def twoSiteSettings : List (List Bool) :=
  [false, false, true].flatMap fun left =>
    [false, false, true].map fun right => [left, right]

/-- The recorded arithmetic has total cost five across the nine settings, while the displayed
formula counts three. -/
theorem twoSite_prefix_cost :
    twoSiteSettings.length = 9 ∧
      (twoSiteSettings.map printedArithmetic).sum = 5 ∧
      (twoSiteSettings.map completeMatchArithmetic).sum = 3 := by
  decide +kernel

end Qatlib.Papers.ShadowFront25.PrefixCost
