/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ThriftyShadow22.MainResults.GroupedShots
public import Mathlib.Probability.Independence.Basic

/-!
# The law of fresh settings in the execution record

[HelsenWalter2023], Figure 1(b). A finite product of setting laws supplies one draw per
circuit slot. The stored settings retain their joint independence and marginal laws,
regardless of the realized outcomes on the associated shots.
-/

@[expose] public section

namespace Qatlib.Papers.ThriftyShadow22.MainResults

open MeasureTheory ProbabilityTheory

/-- Execute the grouped schedule on a finite tape of settings. The fallback is used only
for out-of-range natural labels, which the execution never requests. -/
def tapeRun {S X : Type*} {k m : ℕ} (extra : ℕ) (fallback : S) (tape : Fin k × Fin m → S)
    (observe : ℕ → ℕ → S → ℕ → X) : List (List (ShotBlock S X)) :=
  groupedShots k m extra (fun i j =>
    if hi : i < k then if hj : j < m then tape (⟨i, hi⟩, ⟨j, hj⟩) else fallback else fallback) observe

/-- Read the setting of a circuit slot from a completed trace. -/
def recordedSetting {S X : Type*} (batches : List (List (ShotBlock S X))) (fallback : S)
    (i j : ℕ) : S :=
  ((batches[i]?).bind fun batch => (batch[j]?).map ShotBlock.setting).getD fallback

/-- Looking up any executed slot recovers the corresponding entry of the input tape. -/
theorem recorded_setting_eq {S X : Type*} {k m : ℕ} (extra : ℕ) (fallback : S)
    (tape : Fin k × Fin m → S) (observe : ℕ → ℕ → S → ℕ → X) (p : Fin k × Fin m) :
    recordedSetting (tapeRun extra fallback tape observe) fallback p.1 p.2 = tape p := by
  simp [recordedSetting, tapeRun, groupedShots, p.1.isLt, p.2.isLt, shootBlock]

/-- All fresh settings in the recorded batches are independent under the product tape law.
Equal circuit values may occur at distinct labels. -/
theorem recorded_settings_independent {S X : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {k m : ℕ} (extra : ℕ) (fallback : S)
    (observe : (Fin k × Fin m → S) → ℕ → ℕ → S → ℕ → X) :
    iIndepFun (fun (p : Fin k × Fin m) tape =>
      recordedSetting (tapeRun extra fallback tape (observe tape)) fallback p.1 p.2)
      (Measure.pi fun _ : Fin k × Fin m => μ) := by
  simp only [recorded_setting_eq]
  exact iIndepFun_pi (μ := fun _ : Fin k × Fin m => μ) (X := fun _ s => s)
    (fun _ => aemeasurable_id)

/-- The setting in every slot has the stipulated circuit law, even if the outcome sampler
depends on all the settings. -/
theorem recorded_setting_marginal {S X : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {k m : ℕ} (extra : ℕ) (fallback : S)
    (observe : (Fin k × Fin m → S) → ℕ → ℕ → S → ℕ → X) (p : Fin k × Fin m) :
    MeasurePreserving (fun tape =>
      recordedSetting (tapeRun extra fallback tape (observe tape)) fallback p.1 p.2)
      (Measure.pi fun _ : Fin k × Fin m => μ) μ := by
  simp only [recorded_setting_eq]
  exact measurePreserving_eval (fun _ : Fin k × Fin m => μ) p

end Qatlib.Papers.ThriftyShadow22.MainResults
