/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.DenseDualShad25.Reconstruction

/-!
# Exact inverse laws for the DDB measurement channel

Theorem 1 of [Wang, arXiv:2408.16244v6](https://arxiv.org/abs/2408.16244v6),
Eqs. (3)–(4), states that the reconstruction channel inverts the dense-dual-basis
measurement channel. The exact propositions below use `reconstruct`, the
printed formula whose trace correction sits outside the `2d` factor, proved in
`Qatlib.Papers.DenseDualShad25.Reconstruction`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.DenseDualShad25.SourceStatements

open Qatlib.Papers.DenseDualShad25.Reconstruction

/-- In every positive dimension the reconstruction is a left inverse of the DDB
measurement channel. -/
def ReconstructChannelLaw : Prop :=
  ∀ (d : ℕ) (_hd : 0 < d) (ρ : Operator d), reconstruct (channel ρ) = ρ

/-- In every positive dimension the reconstruction is a right inverse of the DDB
measurement channel. -/
def ChannelReconstructLaw : Prop :=
  ∀ (d : ℕ) (_hd : 0 < d) (ρ : Operator d), channel (reconstruct ρ) = ρ

/-- The exact left-inverse statement for the printed reconstruction. -/
theorem reconstruct_channel_exact : ReconstructChannelLaw :=
  fun _ hd ρ => reconstruct_channel hd ρ

/-- The exact right-inverse statement for the printed reconstruction. -/
theorem channel_reconstruct_exact : ChannelReconstructLaw :=
  fun _ hd ρ => channel_reconstruct hd ρ

end Qatlib.Papers.DenseDualShad25.SourceStatements
