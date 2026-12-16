/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AdaptiveFCS25.SlrwSpectrum

/-!
# Exact source statements for the adaptive-depth fermionic shadow paper

[Bian and Wu, 2025](https://arxiv.org/abs/2501.09574v1) control the variance
of their adaptive-depth fermionic classical shadow (ADFCS) for 2-local
Majorana strings through a symmetric lazy random walk (SLRW) on a
one-dimensional lattice of `N = n/2` sites: the propagation rule of their
Eq. (E16), the closed-form propagator of their Eq. (E22), and the SLRW part
`α^L` of the shadow coefficient of their Eqs. (E29)–(E31), whose exact
spectral form is their Lemma 6 (Eqs. (F12) and (F21)). This module records
those three propositions as closed `Prop` definitions at their fixed paper
locators, and establishes each of them from the proof module
`Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum`.

* `SlrwStepLaw`: the one-step propagation rule of Eq. (E16) — the walk moves
  left or right with probability `1/4`, stays with probability `1/2`, and a
  step off the lattice is reflected back onto the endpoint site, so the
  endpoint rows carry total mass `3/4`.
* `SlrwPropagatorLaw`: the analytic solution of the `t`-step walk of
  Eq. (E22) — the transition probability is the uniform `1 / N` plus the
  cosine-mode expansion with per-step decay `cos ^ 2 (π k / 2N)`.
* `AlphaLSpectralLaw`: the diagonal collision mass `3 * α^L` of
  Eqs. (E29)–(E31) in the exact spectral form of Lemma 6 (Eqs. (F12) and
  (F21)).

The paper numbers sites `1, …, N` and sets `N = n/2` with `n` the number of
Majorana modes; the Lean walk of `SlrwSpectrum` numbers sites `0, …, N-1`
(its `cosMode N k μ` is the paper's `cos (π k (μ - 1/2) / N)`), and the
statements here hold for every lattice size `N ≥ 1`, which covers the
paper's setting.

## Main statements

* `slrw_step_exact`, `slrw_propagator_exact`, `alphaL_spectral_exact`: the
  propositions above hold exactly as printed in the source.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.AdaptiveFCS25.SourceStatements

open Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

/-- The propagation rule of [Bian and Wu, 2025], Eq. (E16): for a lattice of
`N ≥ 1` sites, one step of the symmetric lazy random walk acts on a site
function `g` by averaging the left and right neighbors with weight `1/4`,
keeping the site with weight `1/2`, and reflecting an attempted step off the
lattice back onto the endpoint site with weight `1/4`, so an interior site
receives `1/4 g (μ-1) + 1/2 g μ + 1/4 g (μ+1)` and the two endpoint sites
receive `3/4` of themselves plus `1/4` of their single neighbor. -/
def SlrwStepLaw : Prop :=
  ∀ (N : ℕ) (_hN : 0 < N) (μ : Fin N) (g : ℕ → ℝ),
    ∑ ν : Fin N, slrwStep N μ ν * g ν.val =
      (if 0 < μ.val then 1 / 4 * g (μ.val - 1) else 0)
        + 1 / 2 * g μ.val
        + (if μ.val + 1 < N then 1 / 4 * g (μ.val + 1) else 0)
        + (if μ.val = 0 then 1 / 4 * g 0 else 0)
        + (if μ.val + 1 = N then 1 / 4 * g μ.val else 0)

/-- The analytic propagator of [Bian and Wu, 2025], Eq. (E22): for a lattice
of `N ≥ 1` sites, the `t`-step transition probability of the symmetric lazy
random walk from the site `μ` to the site `i` is the uniform mass `1 / N`
plus the cosine-mode expansion `2 / N ∑ k = 1, …, N-1` with mode values
`cos (π k (μ + 1/2) / N)` and `cos (π k (i + 1/2) / N)` (the paper's
half-integer grid `cos (π k (μ - 1/2) / N)` under 1-based numbering) and
per-step decay `slrwLambda N k ^ t = cos ^ 2t (π k / 2N)`. -/
def SlrwPropagatorLaw : Prop :=
  ∀ (N : ℕ) (_hN : 0 < N) (t : ℕ) (μ i : Fin N),
    (slrwStep N ^ t) μ i = 1 / (N : ℝ) + ∑ k ∈ Finset.Ico 1 N,
      (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t

/-- The exact spectral form of the SLRW part of the shadow coefficient of
[Bian and Wu, 2025], Eqs. (E29)–(E31) with Lemma 6 (Eqs. (F12) and (F21)):
for a lattice of `N ≥ 1` sites, three times the diagonal collision mass of
two independent `t`-step walks started at `i` and `j` equals the uniform
mass `1 / N` plus the mode sum `1 / N ∑ k = 1, …, N-1` of
`[cos (π k (i - j) / N) + cos (π k (i + j + 1) / N)] * cos ^ 2t (π k / 2N) ^ 2`
(the paper's `cos (kπ (i + j - 1) / N)` under 1-based numbering, and its
`cos ^ 4t (π k / 2N)` decay over the odd depth `d = 2t + 1`). -/
def AlphaLSpectralLaw : Prop :=
  ∀ (N : ℕ) (_hN : 0 < N) (t : ℕ) (i j : Fin N),
    3 * alphaLDiag t i j = 1 / (N : ℝ) + ∑ k ∈ Finset.Ico 1 N, (1 / (N : ℝ))
      * (Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ))
        + Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) + (j.val : ℝ) + 1) / (N : ℝ)))
      * (slrwLambda N k) ^ (2 * t)

/-- The propagation rule of Eq. (E16) holds exactly as printed: the step
kernel of `SlrwSpectrum` implements the paper's operator `L`. -/
theorem slrw_step_exact : SlrwStepLaw :=
  fun _ hN μ g => slrwStep_apply hN μ g

/-- The analytic propagator of Eq. (E22) holds exactly as printed: the
`t`-step kernel of the walk admits the paper's cosine-mode closed form. -/
theorem slrw_propagator_exact : SlrwPropagatorLaw :=
  fun _ hN t μ i => slrw_propagator_apply hN t μ i

/-- The spectral form of `3 * α^L` of Lemma 6 (Eqs. (F12) and (F21)), in the
setting of Eqs. (E29)–(E31), holds exactly as printed. -/
theorem alphaL_spectral_exact : AlphaLSpectralLaw :=
  fun _ hN t i j => alphaL_formula hN t i j

end Qatlib.Papers.AdaptiveFCS25.SourceStatements
