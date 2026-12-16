/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.GroupedShadowMeans
public import QatlibClassicalShadows.Papers.ThriftyShadow22.MainResults.GroupedShots
import Mathlib.Tactic

/-!
# Independent circuit batches and the integer confidence radius

[HelsenWalter2023], Figure 1(b) and p. 2 immediately prior to Lemma 1.
The integer-safe radius is the square root of four times the group variance
divided by the number of independent circuits per batch.
-/

@[expose] public section
namespace Qatlib.Papers.ThriftyShadow22.MainResults
open Qatlib Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped Classical BigOperators ComplexOrder

/-- Compute the group average from the actual outcomes retained by the run. -/
noncomputable def storedScore {S A : Type} (f : S → A → ℝ) (block : ShotBlock S A) : ℝ :=
  let xs := block.first :: block.later
  (xs.map (f block.setting)).sum / xs.length

/-- Read the sorted upper median of the equal-sized batch means from the recorded run. -/
noncomputable def storedMedian {S A : Type} (f : S → A → ℝ) (run : List (List (ShotBlock S A))) : ℝ :=
  let scores := run.map (fun batch => (batch.map (storedScore f)).sum / (batch.length:ℝ))
  (scores.mergeSort (· ≤ ·)).getD (run.length/2) 0

/-- For every trajectory, the stored Fig. 1(b) data give precisely the sorted
median of independent-setting group scores used in the probability statement. -/
theorem stored_median_eq {S A : Type} [Fintype S] [Fintype A] (f : S → A → ℝ)
    (K m r : ℕ) (draw : ℕ → ℕ → S) (observe : ℕ → ℕ → S → ℕ → A)
    (p : FinDist (S × (Fin (r+1) → A))) :
    storedMedian f (groupedShots K m r draw observe) =
      p.medianOfMeans (groupAverage f) (fun (k : Fin K) (j : Fin m) =>
        (draw k j, fun b : Fin (r+1) => observe k j (draw k j) b)) := by
  have group (k : Fin K) (j : Fin m) :
      storedScore f (shootBlock r (draw k j) (observe k j)) =
        groupAverage f (draw k j, fun b : Fin (r+1) => observe k j (draw k j) b) := by
    simp only [storedScore, shot_block_outcomes, List.map_ofFn, List.sum_ofFn, List.length_ofFn,
      groupAverage, FinDist.avg, Function.comp_def]
    rfl
  simp only [storedMedian, groupedShots, List.length_ofFn, List.map_ofFn, Function.comp_def, group,
    List.sum_ofFn, FinDist.medianOfMeans, FinDist.avg]

/-- Execute the recorded protocol on the sampled groups, using the same
stored circuit and the corresponding physical outcome at each in-range label. -/
def measuredRun {S A : Type} {K m : ℕ} (hk : 0<K) (hm : 0<m) (r : ℕ)
    (ω : Fin K → Fin m → S × (Fin (r+1) → A)) : List (List (ShotBlock S A)) :=
  letI : NeZero K := ⟨hk.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  groupedShots K m r (fun k j => (ω (Fin.ofNat K k) (Fin.ofNat m j)).1)
    (fun k j _ b => (ω (Fin.ofNat K k) (Fin.ofNat m j)).2 (Fin.ofNat (r+1) b))

/-- Reading a completed physical run on a sampled tape equals the statistical
payoff computed on that same tape, pointwise before averaging. -/
theorem measured_readout {S A : Type} [Fintype S] [Fintype A] {K m : ℕ}
    (hk : 0<K) (hm : 0<m) (r : ℕ) (p : FinDist (S × (Fin (r+1) → A))) (f : S → A → ℝ)
    (ω : Fin K → Fin m → S × (Fin (r+1) → A)) :
    storedMedian f (measuredRun hk hm r ω) = p.medianOfMeans (groupAverage f) ω := by
  let : NeZero K := ⟨hk.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  rw [measuredRun, stored_median_eq f _ _ _ _ _ p]
  simp only [Fin.ofNat_val_eq_self]

/-- With KR dividing N and K exactly the required ceiling, the corrected radius
has failure probability at most δ. It uses N/R independent settings and N shots.
Zero-variance physical scores are included. -/
theorem rounded_group_confidence {S : Type} [Fintype S] {D N K R : ℕ}
    (μ : FinDist S) (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1)
    (hK : K = ⌈8 * Real.log (1/δ)⌉₊) (hN : 0 < N) (hR : 0 < R) (hdvd : K*R ∣ N) :
    let m := N/(K*R)
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) R
    let f := groupAverage (fun u b => ensembleStatistic μ U hM O (u,b))
    K*m = N/R ∧ (K*m)*R = N ∧
      batchMass p (fun ω : Fin K → Fin m → S × (Fin R → Fin D) =>
        Real.sqrt (4*p.variance f/(m:ℝ)) < |p.medianOfMeans f ω-(Matrix.trace (O*ρ)).re|) ≤ δ := by
  intro m p f
  have logpos : 0 < Real.log (1/δ) := Real.log_pos (by rw [one_lt_div hδ]; simpa)
  have kreal : 8 * Real.log (1/δ) ≤ (K:ℝ) := hK ▸ Nat.le_ceil _
  have hk : 0<K := by exact_mod_cast (show (0:ℝ)<K by linarith)
  have hKR := Nat.mul_pos hk hR
  have count : K*R*m = N := Nat.mul_div_cancel' hdvd
  have hm : 0<m := (Nat.mul_pos_iff_of_pos_left hKR).mp (count ▸ hN)
  have shots : K*m*R=N := by simpa only [Nat.mul_right_comm K m R] using count
  have fresh : K*m=N/R := by rw [←shots, Nat.mul_div_cancel _ hR]
  refine ⟨fresh,shots,?_⟩
  have mean : p.expect f = _ := grouped_shadow_expect μ U hU hM ρ O hρ hR
  rw [← mean]
  exact variance_radius_confidence p f hk hm δ hδ kreal

/-- Confidence for the final scalar read directly out of a Fig. 1(b) run.
There are K*m measured circuits and K*m*(r+1) physical outcomes. -/
theorem measured_run_confidence {S : Type} [Fintype S] {D K m : ℕ} (r : ℕ)
    (μ : FinDist S) (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) (δ : ℝ) (hp : 0<δ) (hk : 0<K) (hm : 0<m)
    (kgrid : K = ⌈8*Real.log (1/δ)⌉₊) :
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) (r+1)
    let score := fun u b => ensembleStatistic μ U hM O (u,b)
    batchMass p (fun ω : Fin K → Fin m → _ =>
      Real.sqrt (4*p.variance (groupAverage score)/(m:ℝ)) <
        |storedMedian score (measuredRun hk hm r ω)-(Matrix.trace (O*ρ)).re|) ≤ δ := by
  intro p score
  have hr : 0<r+1 := by omega
  have mean := grouped_shadow_expect μ U hU hM ρ O hρ hr
  simp_rw [measured_readout hk hm r p score]
  rw [←mean]
  exact variance_radius_confidence p (groupAverage score) hk hm δ hp (kgrid ▸ Nat.le_ceil _)

/-- On an exact logarithmic grid the corrected radius equals the printed
radius, since there are K independent batches with m settings each. -/
theorem exact_grid_radius {K m : ℕ} (hm : 0<m) (hk : 0<K) (V δ : ℝ)
    (grid : (K:ℝ) = 8*Real.log (1/δ)) :
    Real.sqrt (4*V/(m:ℝ)) = Real.sqrt (32*V*Real.log (1/δ)/(K*m)) := by
  apply congrArg Real.sqrt
  field_simp
  rw [grid]
  ring

end Qatlib.Papers.ThriftyShadow22.MainResults
