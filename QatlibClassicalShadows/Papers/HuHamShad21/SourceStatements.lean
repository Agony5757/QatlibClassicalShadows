/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HuHamShad21.ZeroTimeReadout

/-!
# Exact source statement for the zero-time Hamiltonian shadow record

[HuHamShad21], Sec. "Hamiltonian-Driven Shadow Tomography", Eq. (9) and the
following paragraph on physical page 3
([arXiv:2102.10132v2](https://arxiv.org/abs/2102.10132v2)). At zero evolution time the
paper's quantum channel reduces to the diagonal part of the density matrix and is
therefore not invertible: the computational-basis measurement has lost the
off-diagonal information.

## Main statements

* `ZeroTimeNoInverse`: the full versioned proposition for the zero-time obstruction.
* `zero_time_no_inverse_exact`: the paper module establishes the entire proposition.

## References

* [Hu, You, 2021][HuHamShad21]
-/

public section

set_option autoImplicit false
open scoped Matrix ComplexOrder

namespace Qatlib.Papers.HuHamShad21.SourceStatements

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HuHamShad21.ZeroTimeReadout

/-- Eq. (9) and the following paragraph of the source: for every one-qubit Hamiltonian
and every decoder from the zero-time computational record to a one-qubit operator, some
density operator is not recovered, because states with equal computational diagonal and
different off-diagonal phase share one record. -/
def ZeroTimeNoInverse : Prop :=
  ∀ H : Operator 2, ¬ ∃ decode : (Fin 2 → ℝ) → Operator 2,
    ∀ ρ : Operator 2, IsDensityOperator ρ → decode (record H 0 ρ) = ρ

/-- The paper proof module establishes the entire versioned proposition of Eq. (9). -/
theorem zero_time_no_inverse_exact : ZeroTimeNoInverse :=
  zero_time_no_inverse

end Qatlib.Papers.HuHamShad21.SourceStatements
