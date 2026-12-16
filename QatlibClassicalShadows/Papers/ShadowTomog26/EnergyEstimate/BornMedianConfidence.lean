/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian
public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.ActualPauli

/-!
# Born scores and high-confidence Pauli shadow estimates

The coordinate inverse-inclusion score has second moment exactly
the reciprocal of its inclusion probability. The same normalized
joint Born record feeds all coordinate estimates. The energy estimate
also uses an actual Born record and inherits the paper's fractional
cover variance budget for a suitable context distribution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.FiniteStats.BornEstimator
open Qatlib.Concepts.ShadowModels.ProductPOVM
open Qatlib.Concepts.ShadowModels.GraphBodies
open Qatlib.Foundations.GraphFraction.CoverLP
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ShadowTomog26.EnergyEstimate

namespace Qatlib.Papers.ShadowTomog26.EnergyEstimate

variable {V K Ω d : Type} [DecidableEq V] [Fintype K] [Fintype Ω] [Fintype d] [DecidableEq d]

/-- The normalized finite law of one chosen context and its actual Born outcome. -/
def bornShotDist {S : V → HermitianMat d ℂ} (M : JointScheme (K := K) (Ω := Ω) S)
    (q : K → ℝ) (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1) (ρ : MState d) :
    FinDist (K × Ω) where
  prob := bornLaw M q ρ
  nonneg := bornLaw_nonneg M q hq ρ
  sum_one := bornLaw_normalized M q hsum ρ

/-- Score for one observable. When the context omits it, the sign is zero. -/
def coordinateScore {S : V → HermitianMat d ℂ} (M : JointScheme (K := K) (Ω := Ω) S)
    (q : K → ℝ) (i : V) (ω : K × Ω) : ℝ :=
  M.sign ω.1 i ω.2 / inclusion M q i

/-- Actual coordinate score mean and exact variance under the joint Born law. -/
theorem coordinate_score_moments {S : V → HermitianMat d ℂ}
    (M : JointScheme (K := K) (Ω := Ω) S) (q : K → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1) (ρ : MState d) (i : V)
    (hi : 0 < inclusion M q i) :
    let p := bornShotDist M q hq hsum ρ
    p.expect (coordinateScore M q i) = ρ.exp_val (S i) ∧
      p.variance (coordinateScore M q i) = (inclusion M q i)⁻¹ - (ρ.exp_val (S i)) ^ 2 := by
  have hm : mean (bornLaw M q ρ) (coordinateScore M q i) = ρ.exp_val (S i) := by
    have he : mean (bornLaw M q ρ) (coordinateScore M q i) =
        mean (bornLaw M q ρ) (fun ω => M.sign ω.1 i ω.2) / inclusion M q i := by
      simp only [mean, coordinateScore, mul_div_assoc, Finset.sum_div]
    rw [he, born_sign_mean]
    exact mul_div_cancel_left₀ _ hi.ne'
  have hs : second (bornLaw M q ρ) (coordinateScore M q i) = (inclusion M q i)⁻¹ := by
    have he : second (bornLaw M q ρ) (coordinateScore M q i) =
        second (bornLaw M q ρ) (fun ω => M.sign ω.1 i ω.2) / (inclusion M q i) ^ 2 := by
      simp only [second, mean, coordinateScore, div_pow, mul_div_assoc, Finset.sum_div]
    rw [he, born_sign_second]
    field_simp
  refine ⟨hm, ?_⟩
  change variance (bornLaw M q ρ) (coordinateScore M q i) = _
  rw [variance_eq _ (bornLaw_normalized M q hsum ρ), hm, hs]

variable [Fintype V] [Nonempty V]

/-- A lower bound `γ` on inclusion gives a uniform variance bound `1/γ`
and a simultaneous accuracy guarantee for the same Born records. The
number of physical copies is `medianShotBudget (card V) γ⁻¹ ε δ`. -/
theorem born_coordinate_median_confidence [DecidableEq K] [DecidableEq Ω]
    {S : V → HermitianMat d ℂ} (M : JointScheme (K := K) (Ω := Ω) S) (q : K → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1) (ρ : MState d)
    {γ ε δ : ℝ} (hγ : 0 < γ) (hinc : ∀ i, γ ≤ inclusion M q i) (hε : 0 < ε) (hδ : 0 < δ) :
    let m := medianBlockSize γ⁻¹ ε
    let r := medianHalfWidth (Fintype.card V) δ
    let p := bornShotDist M q hq hsum ρ
    (∑ record ∈ Finset.univ.filter
        (fun record => ∃ i, ε <
          |sharedShotMedian (coordinateScore M q i) r m record - ρ.exp_val (S i)|),
        (sharedShotLaw p r m).prob record) ≤ δ := by
  have hstat (i : V) := coordinate_score_moments M q hq hsum ρ i (hγ.trans_le (hinc i))
  apply shared_shot_median_confidence (bornShotDist M q hq hsum ρ) (coordinateScore M q)
    (fun i => ρ.exp_val (S i)) hε hδ (fun i => (hstat i).1)
  intro i
  rw [(hstat i).2]
  exact (sub_le_self _ (sq_nonneg _)).trans (inv_anti₀ hγ (hinc i))

set_option backward.isDefEq.respectTransparency false in
/-- The actual Pauli energy score attains a median-of-means guarantee with
the fractional-cover variance upper bound. The same context distribution
works for every input density state and every allowed confidence. -/
theorem pauli_energy_median_confidence (n : ℕ) (words : V → PauliWord n)
    (c : V → ℝ) (hc : ∀ i, c i ≠ 0) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let G := pauliGraph n words
    let M := pauliEnergyApparatus n words
    let C : ℝ := ∑ i, |c i| ^ ((2 : ℝ) / 3)
    let a : V → ℝ := fun i => |c i| ^ ((2 : ℝ) / 3) / C
    let v := coverValue G a * C ^ 3
    ∃ (q : Context G → ℝ) (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1),
      (∀ i, 0 < inclusion M q i) ∧ ∀ ρ : MState (Reg n),
        let m := medianBlockSize v ε
        let r := medianHalfWidth 1 δ
        let p := bornShotDist M q hq hsum ρ
        let score := energyScore G M q c
        let θ := ∑ i, c i * ρ.exp_val (pauliObservable n (words i))
        (∑ record ∈ Finset.univ.filter (fun record => ε <
          |sharedShotMedian score r m record - θ|), (sharedShotLaw p r m).prob record) ≤ δ := by
  classical
  dsimp only
  obtain ⟨q, hq, hinc, hstat⟩ := source_energy_actual_variance_bound n words c hc 1 (by decide)
  refine ⟨q, hq.1, hq.2, hinc, ?_⟩
  intro ρ
  let G := pauliGraph n words
  let M := pauliEnergyApparatus n words
  let p := bornShotDist M q hq.1 hq.2 ρ
  let score := energyScore G M q c
  let θ := ∑ i, c i * ρ.exp_val (pauliObservable n (words i))
  have hmean : p.expect score = θ :=
    born_score_unbiased M q ρ c (fun i => (hinc i).ne')
  have hvar := (hstat ρ).2
  rw [shotAverage_variance _ _ (bornLaw_normalized M q hq.2 ρ) 1 (by decide)] at hvar
  simp only [Nat.cast_one, div_one] at hvar
  have h := shared_shot_median_confidence (Z := Unit) p (fun _ => score)
    (fun _ => θ) hε hδ (fun _ => hmean) (fun _ => hvar)
  simp only [Fintype.card_unit] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr
  · ext ω
    simp [score, θ, G, M]
  · exact fun _ _ => rfl

end Qatlib.Papers.ShadowTomog26.EnergyEstimate
