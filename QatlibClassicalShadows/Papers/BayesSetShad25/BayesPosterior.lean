/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Bayes updates on permutable measurement records

[BayesSetShad25], Sec. IV A, Observation IV.1 and Appendix C
([arXiv:2509.18674v2](https://arxiv.org/abs/2509.18674v2)). A measurement record consists of
`N` observed settings with outcomes, each shot contributing a parameter-dependent likelihood
`ℓ θ v`. By the likelihood-principle computation of Appendix C, the posterior of the state
parameter `θ` given the record is the normalization of `prior θ * ∏ ℓ θ (v k)`; every
parameter-free factor of the record law, in particular any adaptive setting policy, cancels
in the normalization. Since the product runs over the same multiset of observed values, the
posterior and the posterior mean are invariant under permutations of the record, which is
the content of Observation IV.1 and the reason permutation-invariant networks suffice.

Minimizing the mean squared error over estimators of a real function `h θ` of the parameter
is the second core identity of Sec. IV A: the exact minimizer is the posterior mean, and the
excess risk of any estimator is the record-weighted sum of its squared deviations from the
posterior mean.

## Main statements

* `posterior_prob_perm` and `posterior_mean_perm`: Observation IV.1, the Bayes update and
  the ideal estimator depend only on the multiset of observed values.
* `posterior_mean_minimal`: the posterior mean of Eq. (1) minimizes the mean squared error
  over all estimators, for any parameter-free record weighting.

## References

* [Cha, Kim and Lee, 2025][BayesSetShad25]
-/

set_option autoImplicit false
open scoped BigOperators

namespace Qatlib.Papers.BayesSetShad25.BayesPosterior

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist

variable {Θ V : Type*} [Fintype Θ] [Fintype V]

/-- The unnormalized posterior weight of a parameter given a measurement record: the prior
mass times the product of the per-shot likelihoods of the observed values (Appendix C). -/
def posteriorWeight (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V) (θ : Θ) : ℝ :=
  prior.prob θ * ∏ k, ℓ θ (ω k)

/-- The total posterior mass of a record: the marginal weight of the observed data. -/
def posteriorMass (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V) : ℝ :=
  ∑ θ, posteriorWeight prior ℓ ω θ

/-- The posterior probability of a parameter given the record. Parameter-free factors of the
record law cancel in this normalization, so any adaptive policy leads to the same update. -/
def posteriorProb (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V) (θ : Θ) : ℝ :=
  posteriorWeight prior ℓ ω θ / posteriorMass prior ℓ ω

/-- The posterior mean of a real parameter function given the record: the ideal Bayesian
estimator whose prediction Eq. (1) approximates. -/
def posteriorMean (prior : FinDist Θ) (ℓ : Θ → V → ℝ) (h : Θ → ℝ) {N : ℕ} (ω : Fin N → V) : ℝ :=
  ∑ θ, posteriorProb prior ℓ ω θ * h θ

/-- The mean squared error of an estimator under the joint law `α ω * posteriorWeight ω θ`
obtained from a prior, the per-shot likelihoods and a parameter-free record weight `α`, which
covers adaptive and non-adaptive protocols alike. -/
def bayesRisk (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (α : (Fin N → V) → ℝ)
    (h : Θ → ℝ) (est : (Fin N → V) → ℝ) : ℝ :=
  ∑ ω, α ω * ∑ θ, posteriorWeight prior ℓ ω θ * (est ω - h θ) ^ 2

omit [Fintype Θ] [Fintype V] in
/-- The per-shot likelihood product over a record equals the product over any permutation of
the record, since both run over the same multiset of observed values. -/
theorem likelihood_prod_perm (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V) (e : Equiv.Perm (Fin N))
    (θ : Θ) :
    ∏ k, ℓ θ (ω (e k)) = ∏ k, ℓ θ (ω k) :=
  Equiv.prod_comp e (fun k => ℓ θ (ω k))

omit [Fintype V] in
/-- Appendix C: the posterior weight of a parameter is invariant under record
permutations. -/
theorem posterior_weight_perm (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V)
    (e : Equiv.Perm (Fin N)) (θ : Θ) :
    posteriorWeight prior ℓ (fun k => ω (e k)) θ = posteriorWeight prior ℓ ω θ := by
  simp only [posteriorWeight]
  rw [likelihood_prod_perm ℓ ω e θ]

omit [Fintype V] in
/-- The total posterior mass of a record is invariant under record permutations. -/
theorem posterior_mass_perm (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V)
    (e : Equiv.Perm (Fin N)) :
    posteriorMass prior ℓ (fun k => ω (e k)) = posteriorMass prior ℓ ω := by
  simp only [posteriorMass]
  exact Finset.sum_congr rfl (fun θ _ => posterior_weight_perm prior ℓ ω e θ)

omit [Fintype V] in
/-- Observation IV.1: the Bayes posterior over the state parameter given the full measurement
record is invariant under permutations of the record. -/
theorem posterior_prob_perm (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V)
    (e : Equiv.Perm (Fin N)) (θ : Θ) :
    posteriorProb prior ℓ (fun k => ω (e k)) θ = posteriorProb prior ℓ ω θ := by
  simp only [posteriorProb]
  rw [posterior_weight_perm prior ℓ ω e θ, posterior_mass_perm prior ℓ ω e]

omit [Fintype V] in
/-- Observation IV.1 for the ideal estimator: the posterior mean of any real parameter
function is invariant under permutations of the record, so the Bayes-optimal prediction
depends only on the multiset of observed values. -/
theorem posterior_mean_perm (prior : FinDist Θ) (ℓ : Θ → V → ℝ) (h : Θ → ℝ) {N : ℕ}
    (ω : Fin N → V) (e : Equiv.Perm (Fin N)) :
    posteriorMean prior ℓ h (fun k => ω (e k)) = posteriorMean prior ℓ h ω := by
  simp only [posteriorMean]
  exact Finset.sum_congr rfl (fun θ _ => by rw [posterior_prob_perm prior ℓ ω e θ])

omit [Fintype V] in
/-- The posterior weights are nonnegative whenever the per-shot likelihoods are. -/
theorem posterior_weight_nonneg (prior : FinDist Θ) (ℓ : Θ → V → ℝ)
    (hℓ : ∀ θ v, 0 ≤ ℓ θ v) {N : ℕ} (ω : Fin N → V) (θ : Θ) :
    0 ≤ posteriorWeight prior ℓ ω θ :=
  mul_nonneg (prior.nonneg θ) (Finset.prod_nonneg (fun k _ => hℓ θ (ω k)))

omit [Fintype V] in
/-- The total posterior mass is nonnegative whenever the per-shot likelihoods are. -/
theorem posterior_mass_nonneg (prior : FinDist Θ) (ℓ : Θ → V → ℝ)
    (hℓ : ∀ θ v, 0 ≤ ℓ θ v) {N : ℕ} (ω : Fin N → V) :
    0 ≤ posteriorMass prior ℓ ω :=
  Finset.sum_nonneg (fun θ _ => posterior_weight_nonneg prior ℓ hℓ ω θ)

omit [Fintype V] in
/-- With positive record mass, the posterior probabilities form a probability
distribution. -/
theorem posterior_prob_sum (prior : FinDist Θ) (ℓ : Θ → V → ℝ) {N : ℕ} (ω : Fin N → V)
    (hpos : 0 < posteriorMass prior ℓ ω) :
    ∑ θ, posteriorProb prior ℓ ω θ = 1 := by
  simp only [posteriorProb]
  rw [← Finset.sum_div]
  exact div_self hpos.ne'

omit [Fintype V] in
/-- The posterior mean satisfies the weighted-average identity linking it to the posterior
weights; when the record mass vanishes all weights vanish as well. -/
theorem posterior_mass_mul_mean (prior : FinDist Θ) (ℓ : Θ → V → ℝ)
    (hℓ : ∀ θ v, 0 ≤ ℓ θ v) (h : Θ → ℝ) {N : ℕ} (ω : Fin N → V) :
    posteriorMass prior ℓ ω * posteriorMean prior ℓ h ω
      = ∑ θ, posteriorWeight prior ℓ ω θ * h θ := by
  by_cases hpos : 0 < posteriorMass prior ℓ ω
  · have hne : posteriorMass prior ℓ ω ≠ 0 := hpos.ne'
    have hmean : posteriorMean prior ℓ h ω
        = (∑ θ, posteriorWeight prior ℓ ω θ * h θ) / posteriorMass prior ℓ ω := by
      simp only [posteriorMean, posteriorProb]
      calc ∑ θ, posteriorWeight prior ℓ ω θ / posteriorMass prior ℓ ω * h θ
          = ∑ θ, (posteriorWeight prior ℓ ω θ * h θ) / posteriorMass prior ℓ ω :=
            Finset.sum_congr rfl (fun θ _ => div_mul_eq_mul_div _ _ _)
        _ = (∑ θ, posteriorWeight prior ℓ ω θ * h θ) / posteriorMass prior ℓ ω :=
            (Finset.sum_div (Finset.univ : Finset Θ)
              (fun θ => posteriorWeight prior ℓ ω θ * h θ) (posteriorMass prior ℓ ω)).symm
    rw [hmean]
    field_simp
  · have hzero : ∀ θ, posteriorWeight prior ℓ ω θ = 0 := by
      intro θ
      by_contra hcon
      have hn := posterior_weight_nonneg prior ℓ hℓ ω θ
      have hgt : 0 < posteriorWeight prior ℓ ω θ := by
        rcases lt_or_eq_of_le hn with hlt | heq
        · exact hlt
        · exact absurd heq.symm hcon
      have hge : posteriorWeight prior ℓ ω θ ≤ ∑ θ', posteriorWeight prior ℓ ω θ' :=
        Finset.single_le_sum
          (f := fun θ' => posteriorWeight prior ℓ ω θ')
          (fun θ' _ => posterior_weight_nonneg prior ℓ hℓ ω θ') (Finset.mem_univ θ)
      have hlt : 0 < posteriorMass prior ℓ ω := lt_of_lt_of_le hgt hge
      exact absurd hlt hpos
    have hmeanzero : posteriorMean prior ℓ h ω = 0 := by
      simp only [posteriorMean, posteriorProb, hzero]
      simp
    simp [hmeanzero, hzero]

/-- For any weights and their weighted mean, the weighted sum of squared deviations from a
constant splits into the squared deviation from the mean plus the weighted variance. -/
theorem weighted_square_split {ι : Type*} [Fintype ι] (w : ι → ℝ) (h : ι → ℝ) (m c : ℝ)
    (hm : (∑ i, w i) * m = ∑ i, w i * h i) :
    ∑ i, w i * (c - h i) ^ 2
      = (∑ i, w i) * (c - m) ^ 2 + ∑ i, w i * (h i - m) ^ 2 := by
  have hpt : ∀ i, w i * (c - h i) ^ 2
      = w i * (c - m) ^ 2 + w i * (h i - m) ^ 2 - 2 * (c - m) * (w i * (h i - m)) := by
    intro i
    ring
  have hcenter : ∑ i, w i * (h i - m) = 0 := by
    have hsplit : ∑ i, w i * (h i - m) = ∑ i, (w i * h i - w i * m) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsplit, Finset.sum_sub_distrib]
    have hwm : (∑ i, w i) * m = ∑ i, w i * m :=
      Finset.sum_mul (Finset.univ : Finset ι) w m
    rw [hwm] at hm
    linarith
  calc ∑ i, w i * (c - h i) ^ 2
      = ∑ i, (w i * (c - m) ^ 2 + w i * (h i - m) ^ 2 - 2 * (c - m) * (w i * (h i - m))) :=
        Finset.sum_congr rfl (fun i _ => hpt i)
    _ = ∑ i, (w i * (c - m) ^ 2 + w i * (h i - m) ^ 2) - 2 * (c - m) * ∑ i, w i * (h i - m) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ i, (w i * (c - m) ^ 2 + w i * (h i - m) ^ 2) := by
        rw [hcenter]
        ring
    _ = (∑ i, w i) * (c - m) ^ 2 + ∑ i, w i * (h i - m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- Sec. IV A: minimizing the mean squared error over estimators computes the posterior mean.
The exact identity decomposes the risk of any estimator into the risk of the posterior mean
plus its record-weighted squared deviation from the posterior mean. -/
theorem bayes_risk_decomposition (prior : FinDist Θ) (ℓ : Θ → V → ℝ)
    (hℓ : ∀ θ v, 0 ≤ ℓ θ v) {N : ℕ} (α : (Fin N → V) → ℝ)
    (h : Θ → ℝ) (est : (Fin N → V) → ℝ) :
    bayesRisk prior ℓ α h est
      = bayesRisk prior ℓ α h (posteriorMean prior ℓ h)
        + ∑ ω, α ω * posteriorMass prior ℓ ω * (est ω - posteriorMean prior ℓ h ω) ^ 2 := by
  have key : ∀ ω : Fin N → V,
      α ω * ∑ θ, posteriorWeight prior ℓ ω θ * (est ω - h θ) ^ 2
      = α ω * ∑ θ, posteriorWeight prior ℓ ω θ * (posteriorMean prior ℓ h ω - h θ) ^ 2
        + α ω * posteriorMass prior ℓ ω * (est ω - posteriorMean prior ℓ h ω) ^ 2 := by
    intro ω
    have hmass : posteriorMass prior ℓ ω * posteriorMean prior ℓ h ω
        = ∑ θ, posteriorWeight prior ℓ ω θ * h θ :=
      posterior_mass_mul_mean prior ℓ hℓ h ω
    have hsumeq : ∑ θ, posteriorWeight prior ℓ ω θ * (h θ - posteriorMean prior ℓ h ω) ^ 2
        = ∑ θ, posteriorWeight prior ℓ ω θ * (posteriorMean prior ℓ h ω - h θ) ^ 2 :=
      Finset.sum_congr rfl (fun θ _ => by ring)
    have hsplit := weighted_square_split (fun θ => posteriorWeight prior ℓ ω θ) h
      (posteriorMean prior ℓ h ω) (est ω) hmass
    have hmasssum : ∑ θ, posteriorWeight prior ℓ ω θ = posteriorMass prior ℓ ω := rfl
    rw [hsplit, hmasssum, hsumeq]
    ring
  simp only [bayesRisk]
  calc ∑ ω, α ω * ∑ θ, posteriorWeight prior ℓ ω θ * (est ω - h θ) ^ 2
      = ∑ ω, (α ω * ∑ θ, posteriorWeight prior ℓ ω θ * (posteriorMean prior ℓ h ω - h θ) ^ 2
          + α ω * posteriorMass prior ℓ ω * (est ω - posteriorMean prior ℓ h ω) ^ 2) :=
        Finset.sum_congr rfl (fun ω _ => key ω)
    _ = (∑ ω, α ω * ∑ θ, posteriorWeight prior ℓ ω θ * (posteriorMean prior ℓ h ω - h θ) ^ 2)
        + ∑ ω, α ω * posteriorMass prior ℓ ω * (est ω - posteriorMean prior ℓ h ω) ^ 2 :=
        Finset.sum_add_distrib

/-- Sec. IV A: the posterior mean is the mean-squared-error optimal estimator of `h θ` under
any parameter-free record weighting, so training on the squared loss computes the Bayes
estimator of Eq. (1). -/
theorem posterior_mean_minimal (prior : FinDist Θ) (ℓ : Θ → V → ℝ)
    (hℓ : ∀ θ v, 0 ≤ ℓ θ v) {N : ℕ} (α : (Fin N → V) → ℝ) (hα : ∀ ω, 0 ≤ α ω)
    (h : Θ → ℝ) (est : (Fin N → V) → ℝ) :
    bayesRisk prior ℓ α h (posteriorMean prior ℓ h) ≤ bayesRisk prior ℓ α h est := by
  have hnonneg : ∀ ω : Fin N → V,
      0 ≤ α ω * posteriorMass prior ℓ ω * (est ω - posteriorMean prior ℓ h ω) ^ 2 := by
    intro ω
    exact mul_nonneg (mul_nonneg (hα ω) (posterior_mass_nonneg prior ℓ hℓ ω)) (sq_nonneg _)
  rw [bayes_risk_decomposition prior ℓ hℓ α h est]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun ω _ => hnonneg ω))

end Qatlib.Papers.BayesSetShad25.BayesPosterior
