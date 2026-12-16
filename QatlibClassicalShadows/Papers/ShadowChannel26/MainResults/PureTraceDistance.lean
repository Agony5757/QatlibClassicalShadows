/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.PureTargetEntrywiseBound
import Qatlib.Concepts.Information.Instruments.InstrumentCore.PovmBridge.MeasurementNetwork
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Rank-one saturation of pure-state trace distance

For two distinct pure density matrices, their difference has a unique
positive eigendirection. The rank-one effect on that direction realizes half
the trace norm, as in Lemma A.6 of the fixed paper. The result uses the
Schatten one-norm on the full finite dimension.

<https://arxiv.org/html/2606.13638v2#A1.SS2>
-/

namespace Qatlib.Papers.ShadowChannel26.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Concepts.MixedFidelity.FidelityMetric.PureTargetEntrywiseBound
open Qatlib.Concepts.InstrumentCore.PovmBridge (trace_mul_outerProduct)

set_option autoImplicit false
set_option warningAsError true

/-- For distinct pure states, a normalized positive eigenvector yields a rank-one effect
attaining half their trace-norm difference. -/
theorem pure_trace_distance_attained {I : Type} [Fintype I] [DecidableEq I]
    (v w : QState I) (hv : Normalized v) (hw : Normalized w)
    (hne : outerProduct v ≠ outerProduct w) :
    let Δ := outerProduct v - outerProduct w
    ∃ (e : QState I) (value : ℝ), Normalized e ∧ 0 < value ∧
      Δ *ᵥ e = (value : ℂ) • e ∧ Δ.traceNorm = 2 * ((outerProduct e * Δ).trace).re := by
  let Δ := outerProduct v - outerProduct w
  change ∃ (e : QState I) (value : ℝ), Normalized e ∧ 0 < value ∧
    Δ *ᵥ e = (value : ℂ) • e ∧ Δ.traceNorm = 2 * ((outerProduct e * Δ).trace).re
  have hΔ : Δ.IsHermitian := (outerProduct_isHermitian v).sub (outerProduct_isHermitian w)
  have htr : Δ.trace = 0 := by
    simp only [Δ, Matrix.trace_sub, (outerProduct_density hv).2, (outerProduct_density hw).2,
      sub_self]
  have huniq := pureTarget_sub_positive_eigenvalue_unique v (outerProduct w)
    (outerProduct_density hw).1 hΔ
  rcases halfTraceNorm_eq_positive_eigenvalue_or_zero Δ hΔ htr huniq with hz | ⟨i, hi, hHalf⟩
  · have hz' : Δ.traceNorm = 0 := by linarith
    exact (hne (sub_eq_zero.mp ((Matrix.traceNorm_zero_iff Δ).1 hz'))).elim
  · let e : QState I := ⇑(hΔ.eigenvectorBasis i)
    have he : Qatlib.Foundations.PureStateMath.Inner e e = 1 := by
      rw [← inner_euclidean_fromVec]
      exact hΔ.eigenvectorBasis.inner_eq_one i
    have hei : Δ *ᵥ e = (hΔ.eigenvalues i : ℂ) • e :=
      hΔ.mulVec_eigenvectorBasis i
    have htrace : ((outerProduct e * Δ).trace).re = hΔ.eigenvalues i := by
      rw [Matrix.trace_mul_comm, trace_mul_outerProduct, hei,
        Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right, he, mul_one, Complex.ofReal_re]
    refine ⟨e, hΔ.eigenvalues i, (normalized_iff_inner_self e).2 he, hi, hei, ?_⟩
    rw [htrace]
    linarith

end Qatlib.Papers.ShadowChannel26.MainResults
