/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.MeasurementStatisticsDefs
import Mathlib.Tactic.Ring

/-!
# Predictable measurements and exact conditional means

Each node fixes a density operator and an exact reconstruction before the next
observation. The complete outcome tape uses the corresponding product of
conditional Born weights. Its accumulated error is centered even when the next
state and reconstruction depend on the realized outcome.

See [the fixed preprint, §II and Appendix A](https://arxiv.org/pdf/2603.05137v2#page=4).
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.NonIidShad26.Predictable

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {O : Type} [Fintype O] {d : ℕ}

/-- A predictable node carries a physical preparation and any exact real dual coefficients. -/
structure Round (E : FinitePOVM O d) where
  state : Operator d
  density : IsDensityOperator state
  observable : Operator d
  score : O → ℝ
  reconstruction : (∑ outcome, (score outcome : ℂ) • E.effect outcome) = observable

/-- Conditional outcome probabilities are the actual physical Born probabilities. -/
def born {E : FinitePOVM O d} (r : Round E) : FinDist O :=
  povmRecordLaw E r.state r.density

/-- The round's actual target is the trace of its observable in its prepared state. -/
def target {E : FinitePOVM O d} (r : Round E) : ℝ :=
  (Matrix.trace (r.observable * r.state)).re

/-- Real coefficients with the exact operator reconstruction give the true conditional mean. -/
theorem born_mean {E : FinitePOVM O d} (r : Round E) :
    (born r).expect r.score = target r := by
  rw [target, ← r.reconstruction, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_comm _ _

/-- The residual second moment splits into conditional variance and squared prediction error. -/
theorem born_residual {E : FinitePOVM O d} (r : Round E) (c : ℝ) :
    (born r).expect (fun k => (r.score k - c) ^ 2) =
      (born r).variance r.score + (target r - c) ^ 2 := by
  classical
  let p := born r
  let m := target r
  have hmean : p.expect r.score = m := born_mean r
  have hsum : ∑ k, p.prob k * r.score k = m := hmean
  have hone : ∑ k, p.prob k = 1 := p.sum_one
  rw [FinDist.variance_eq_expect_sq_sub, born_mean r]
  change (∑ k, p.prob k * (r.score k - c) ^ 2) =
    ((∑ k, p.prob k * r.score k ^ 2) - m ^ 2) + (m - c) ^ 2
  rw [show (∑ k, p.prob k * (r.score k - c) ^ 2) =
      ∑ k, (p.prob k * r.score k ^ 2 - (2 * c) * (p.prob k * r.score k) +
        c ^ 2 * p.prob k) from Finset.sum_congr rfl (fun _ _ => by ring),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum, hone]
  ring

/-- The tape retains every observed outcome in order. -/
def Tape (O : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => O × Tape O n

/-- Give tapes their usual product enumeration. -/
@[instance_reducible] def tapeFintype (O : Type) [Fintype O] : (n : ℕ) → Fintype (Tape O n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
      letI := tapeFintype O n
      inferInstanceAs (Fintype (O × Tape O n))

instance (n : ℕ) : Fintype (Tape O n) := tapeFintype O n

/-- A fixed-horizon protocol can choose a different next node after every outcome. -/
inductive Protocol (E : FinitePOVM O d) : ℕ → Type
  | stop : Protocol E 0
  | step {n : ℕ} (now : Round E) (next : O → Protocol E n) : Protocol E (n + 1)

/-- Apply each conditional Born law at the node reached by the tape. -/
def pathMass {E : FinitePOVM O d} : {n : ℕ} → Protocol E n → Tape O n → ℝ
  | _, .stop, _ => 1
  | _, .step r next, tape =>
      (born r).prob tape.1 * pathMass (next tape.1) tape.2

/-- The accumulated error subtracts the real target of each visited node. -/
def pathError {E : FinitePOVM O d} : {n : ℕ} → Protocol E n → Tape O n → ℝ
  | _, .stop, _ => 0
  | _, .step r next, tape =>
      r.score tape.1 - target r + pathError (next tape.1) tape.2

/-- Conditional Born weights produce nonnegative probabilities for the entire tape. -/
theorem path_nonneg {E : FinitePOVM O d} {n : ℕ} (P : Protocol E n) (tape : Tape O n) :
    0 ≤ pathMass P tape := by
  induction P with
  | stop => exact zero_le_one
  | step r _ ih => exact mul_nonneg ((born r).nonneg tape.1) (ih tape.1 tape.2)

/-- The full adaptive tape law is normalized. -/
theorem path_sum_one {E : FinitePOVM O d} {n : ℕ} (P : Protocol E n) :
    ∑ tape : Tape O n, pathMass P tape = 1 := by
  induction P with
  | stop =>
      change (∑ _ : Unit, (1 : ℝ)) = 1
      simp
  | @step k r next ih =>
      change (∑ t : O × Tape O k, (born r).prob t.1 * pathMass (next t.1) t.2) = 1
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ih, mul_one]
      exact (born r).sum_one

/-- The expected sum of errors is zero for the realized, history-dependent trajectory. -/
theorem path_centered {E : FinitePOVM O d} {n : ℕ} (P : Protocol E n) :
    ∑ tape : Tape O n, pathMass P tape * pathError P tape = 0 := by
  induction P with
  | stop => simp [pathError]
  | @step k r next ih =>
      change (∑ t : O × Tape O k, (born r).prob t.1 * pathMass (next t.1) t.2 *
        (r.score t.1 - target r + pathError (next t.1) t.2)) = 0
      rw [Fintype.sum_prod_type]
      calc
        ∑ o : O, ∑ t : Tape O k, (born r).prob o * pathMass (next o) t *
            (r.score o - target r + pathError (next o) t) =
          ∑ o : O, (born r).prob o * (r.score o - target r) := by
            apply Finset.sum_congr rfl
            intro o _
            simp only [show ∀ t : Tape O k,
              (born r).prob o * pathMass (next o) t *
                (r.score o - target r + pathError (next o) t) =
              ((born r).prob o * (r.score o - target r)) * pathMass (next o) t +
                (born r).prob o * (pathMass (next o) t * pathError (next o) t) by
                    intro t; ring,
              Finset.sum_add_distrib, ← Finset.mul_sum, path_sum_one, ih, mul_one, mul_zero, add_zero]
        _ = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [show (∑ o, (born r).prob o * r.score o) = target r from born_mean r,
            (born r).sum_one, one_mul, sub_self]

/-- Exact finite conditional moments and the resulting full-trajectory law. -/
def PredictableLaw : Prop :=
  ∀ {O : Type} [Fintype O] {d : ℕ} {E : FinitePOVM O d},
    (∀ r : Round E, (born r).expect r.score = target r ∧
      ∀ c : ℝ, (born r).expect (fun k => (r.score k - c) ^ 2) =
        (born r).variance r.score + (target r - c) ^ 2) ∧
    ∀ {n : ℕ} (P : Protocol E n),
      (∀ t : Tape O n, 0 ≤ pathMass P t) ∧
        (∑ t : Tape O n, pathMass P t) = 1 ∧
        (∑ t : Tape O n, pathMass P t * pathError P t) = 0

/-- The predictable finite model verifies the source's local mean and residual identities
and centers the accumulated error under its actual dependent tape law. -/
theorem predictable_law : PredictableLaw := by
  intro O _ d E
  exact ⟨fun r => ⟨born_mean r, born_residual r⟩,
    fun P => ⟨path_nonneg P, path_sum_one P, path_centered P⟩⟩

end Qatlib.Papers.NonIidShad26.Predictable
