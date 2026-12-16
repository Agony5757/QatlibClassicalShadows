/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowNOQE25.AuxiliaryOverlap

/-!
# Scalar auxiliary-overlap reconstruction of the overlap matrix

Section IV B of [Ren et al., arXiv:2504.16008v2](https://arxiv.org/abs/2504.16008v2),
Eqs. (22)–(23), writes the real and imaginary parts of an overlap entry `Sᵢⱼ = z`
through the auxiliary states `(1 + z)/2` and `(1 - i z)/2` of Eq. (19), together
with the reference population `|Sᵢⱼ|²`. This module fixes the two exact scalar
propositions that the ordinary consumer imports; the algebraic reconstruction
lives in `Qatlib.Papers.ShadowNOQE25.AuxiliaryOverlap`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.ShadowNOQE25.SourceStatements

open Qatlib.Papers.ShadowNOQE25.AuxiliaryOverlap

/-- Eq. (22): for every overlap `z`, twice the normalized real auxiliary overlap
minus half the reference population returns `Re z`. -/
def RealAuxiliaryOverlap : Prop :=
  ∀ z : ℂ,
    2 * Complex.normSq ((1 + z) / 2) - (1 / 2 : ℝ) * (1 + Complex.normSq z) = z.re

/-- Eq. (23): for every overlap `z`, twice the normalized imaginary-over-real
auxiliary overlap minus half the reference population returns `Im z`. -/
def ImaginaryAuxiliaryOverlap : Prop :=
  ∀ z : ℂ,
    2 * Complex.normSq ((1 - Complex.I * z) / 2) - (1 / 2 : ℝ) * (1 + Complex.normSq z) = z.im

/-- The real auxiliary overlap recovers the real part for an arbitrary overlap entry. -/
theorem real_auxiliary_overlap_exact : RealAuxiliaryOverlap :=
  real_auxiliary_overlap

/-- The imaginary auxiliary overlap recovers the imaginary part for an arbitrary overlap entry. -/
theorem imaginary_auxiliary_overlap_exact : ImaginaryAuxiliaryOverlap :=
  imaginary_auxiliary_overlap

end Qatlib.Papers.ShadowNOQE25.SourceStatements
