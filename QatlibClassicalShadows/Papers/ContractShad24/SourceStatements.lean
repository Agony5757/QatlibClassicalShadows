/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ContractShad24.ContractiveSize

/-!
# Exact source statements for the contractive operator-size law

[ContractShad24], Eq. (3)
([arXiv:2412.01850v1](https://arxiv.org/abs/2412.01850v1)). The equation records the
operator size of a Pauli word after conjugation by the contractive unitary, split by the
parity of the number `NXY` of `X` and `Y` letters. The odd branch includes the rule that
identity letters are converted to `Z` and hence counted by the output size, while the even
branch leaves every letter and therefore the size unchanged.

## Main statements

* `ContractiveSizeOdd`: the odd branch of Eq. (3) with the identity-insertion rule.
* `ContractiveSizeEven`: the even branch of Eq. (3).
* `contractive_size_odd_exact`: the paper module establishes the odd branch.
* `contractive_size_even_exact`: the paper module establishes the even branch.

## References

* [ContractShad24][ContractShad24]
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.ContractShad24.SourceStatements

open Qatlib.Papers.ContractShad24.ContractiveSize

/-- Odd branch of Eq. (3) with the identity-insertion rule: when `NXY` is odd, every
`Z` becomes `I` and every inserted `I` becomes `Z`, so the output size is `NXY` plus the
number of identity letters in the input word. -/
def ContractiveSizeOdd : Prop :=
  ∀ xs : List Pauli, countXY xs % 2 = 1 → size (contractString xs) = countXY xs + countI xs

/-- Even branch of Eq. (3): when `NXY` is even, the contractive action leaves every
letter unchanged and therefore preserves the operator size. -/
def ContractiveSizeEven : Prop :=
  ∀ xs : List Pauli, countXY xs % 2 = 0 → size (contractString xs) = size xs

/-- The paper proof module establishes the odd branch of Eq. (3) with the
identity-insertion rule. -/
theorem contractive_size_odd_exact : ContractiveSizeOdd :=
  fun xs h => contractString_size_odd xs h

/-- The paper proof module establishes the even branch of Eq. (3). -/
theorem contractive_size_even_exact : ContractiveSizeEven :=
  fun xs h => contractString_size_even xs h

end Qatlib.Papers.ContractShad24.SourceStatements
