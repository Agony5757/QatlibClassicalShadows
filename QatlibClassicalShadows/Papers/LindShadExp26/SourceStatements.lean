/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LindShadExp26.PauliIndexedJump
import all QatlibClassicalShadows.Papers.LindShadExp26.PauliIndexedJump
public import QatlibClassicalShadows.Papers.LindShadExp26.PauliRoleKraus
import all QatlibClassicalShadows.Papers.LindShadExp26.PauliRoleKraus

/-!
# Exact statements at the three Pauli-role locators

The statements record the existing restricted results of
arXiv:2602.14694v1 at their fixed paper locators: the dissipator
coefficient order of Eqs. (1)–(3) on p. 3, the transfer pairing of
Eqs. (5)–(8) on p. 3, and the printed estimator of Eqs. (11)–(14)
on p. 5. Each statement exposes the same finite model for the
ordinary consumer.
-/

public section

set_option autoImplicit false

open Qatlib.Papers.LindShadExp26.PauliIndexedJump
open Qatlib.Papers.LindShadExp26.PauliRoleKraus

namespace Qatlib.Papers.LindShadExp26.SourceStatements

/-- The exact coefficient order of the one-jump dissipator in the stated finite model. -/
def DissipOrder : Prop :=
  expandedJump = lower ∧ dissipator lower id2 = pauli .z ∧
    expandedDissipator (fun p q => (coeff p).mul (coeff q).conj) id2 = pauli .z ∧
    expandedDissipator (fun p q => (coeff q).mul (coeff p).conj) id2 = (pauli .z).scale (-1)

/-- The existing paper proof establishes the entire versioned proposition. -/
theorem dissip_order : DissipOrder := dissipation_order

/-- The exact input and output pairing of the transfer derivative in the stated finite model. -/
def TransferOrder : Prop :=
  ((pauli .z).mul (dissipator lower id2)).trace = GQ.real 2 ∧
    (id2.mul (dissipator lower (pauli .z))).trace = GQ.real 0

/-- The existing paper proof establishes the entire versioned proposition. -/
theorem transfer_pairing : TransferOrder := transfer_order

/-- The exact printed-estimator mismatch of the fixed amplitude-damping channel in the stated finite model. -/
def RoleMismatch : Prop :=
  (noJump.dagger.mul noJump).add ((lower.dagger.mul lower).scale (3 / 4)) = id2 ∧
    average printedScore = 0 ∧ average outputScore = transferZI ∧ transferZI = 3 / 4

/-- The existing paper proof establishes the entire versioned proposition. -/
theorem role_mismatch : RoleMismatch := source_mismatch

end Qatlib.Papers.LindShadExp26.SourceStatements
