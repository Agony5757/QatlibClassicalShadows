# Qatlib Classical Shadows

An independent Lean 4 repository for the first C03 batch of the Qatlib 10,000-paper plan. It pins the published Qatlib library at `5d52b36c` and uses the existing finite-distribution and brickwork recurrence results through ordinary imports.

| Paper | Scope |
| --- | --- |
| MinCliffMUB24 | Complete minimal Clifford measurement (MCM) and biased-MCM shadow estimation theory: Lemma 1 Pauli-stabilizer twirl representation of dephasing channels, Proposition 1 / Task 1 `|E| ≥ 2^n + 1` cardinality lower bound from channel equivalence via `SettingMinimum`, Observation 2 disjoint Pauli partition, Proposition 2 Heisenberg S/CZ/H synthesis (`(circuit D)ᴴ Z_m (circuit D) = ± P(m, row D m)`), exact full Clifford depolarizing channel and shadow inverse on all operators, unified `2^n + 1` sampler separating Z-basis (`1/(2^n+1)`) from the `n`-bit finite-field branch (`2^n/(2^n+1)`), Proposition 3 Hankel anti-diagonal mask synthesis (`(2n-1)n ≤ 2n²` binary products), all-to-all `(n+1)`-round parallel S/CZ/H schedule (Algorithm 1), and the three-qubit `x³ + x + 1` cubic quotient example (trace overlap `1/8`, aligned fidelity variance `49/8`). Uniform MCM variance theory (Theorem 1 Cases I–IV, Eqs. (13)–(15), maximally mixed value `(d+1)/d · tr(O₀²)`, `Θ(d)` common-overlap lower bound, Chebyshev and shared-record median-of-means fresh-copy guarantees) and Theorem 2 Eq. (16) off-diagonal coherence variance bound `((d+1)/d) C_{ℓ₁}(O)²` with separate diagonal/off-diagonal strategy and `n`-qubit GHZ fidelity (`C_{ℓ₁} = 1`, constant off-diagonal variance `≤ (2^n+1)/2^n`). Full biased-MCM framework (Eqs. (17)–(21), Theorem 3, Appendix D.1–D.2): canonical MUB decomposition, scalar-observable constant score, zero-weight basis omission, unbiasedness, state-independent bound `∑ B_U² / p_U`, Cauchy–Schwarz optimality of `p_U = B_U / ∑ B_{U'}`, and `Var ≤ (∑ B_U)² ≤ D(O₀)²`. Stabilizer-target biased-MCM theory (Lemma 2 & Proposition 4 Eqs. (22)–(24), Appendix D.3–D.4): affine coset overlap dichotomy `2^{-r_U}` on `2^{r_U}` outcomes (matching `r_U = rank_{F₂}(C_U)` of `U V†`), `∑_U max_b α_{U,b} = 2`, `∑_U B_U = 1 - 2^{-n}`, dimension-independent variance `≤ (1 - 2^{-n})² ≤ 1` (`O(1/ε²)` copies), and exact zero self-variance (`Var = 0` when `ρ = O_V`). Appendix D.5 Algorithm 2 (`findSetting` solving the nonsingular `n × n` `F₂` system Eq. (D22)), Pauli-list biased sampler (`Var ≤ (∑ |α_l|)² = D(O₀)²` with `O(n³ L)` preprocessing), and exact stabilizer sampling pushforward (`p_U = (2^{-r_U} - 2^{-n}) / (1 - 2^{-n})` in `O(n³)` binary operations per sample). |
| EquatStabSh25 | All-to-all CZ schedules with local Pauli readout and unified odd/even-`n` `2n`-depth linear nearest-neighbour (LNN) CNOT networks with `O(n²)` prefix-parity compilation (`≤ 3n²` updates, `n(n-1) ≤ n²` NN CNOT gates, `n(n+1)/2` phase slots) and `O(n)` classical XOR-and-reversal postprocessing realize the real and complex Born label laws and the Eqs. (3)–(4) matrix parametrizations. Both ensembles have exact distinct projector counts, first/second/third projector moments, POVM completeness, joint channel inversion and frame-operator informational completeness (ESPOVM alone has a null mode; ESPOVM + Z-basis has an explicit inverse; RESPOVM + Z-basis spans transpose-symmetric operators). Paired measurements give simultaneous confidence and sample-mean MSE/Chebyshev complexity for Hermitian observables in the complex scheme and real symmetric observables in the real scheme, sharpened via the Appendix B Lemma 3 third-moment contraction bounds (14/13 equatorial bounds and refined complex variance constant 15), together with exact pure-state 2-design average variances and asymptotic limits (`1/2` for RESPOVM, `1` for ESPOVM and randomized Clifford, Theorem 2(ii)–(iii) copy constants `136`/`68`), single-copy reduction for constant-diagonal observables, terminal bit-flip parity invariance, GHZ/W per-sample scores, the Eq. (21) conjugation boundary, and the Section V Fig. 5(a) two-storey CZ state-injection Pauli-to-dephasing noise transformation (`4/5 η` for two-qubit depolarizing noise) with weight-preserving `Z`-error commutation through equatorial readout. |
| BrickShad23 | Gate-distribution measurement frame operators, right-Pauli invariance and Pauli-basis diagonalization, unbiased inverse-frame Pauli snapshots and canonical dual reconstruction (Eqs. (5)–(7)), general finite unitary 2-design moments (Lemma 6 Eqs. (41)–(44)) plus the explicit 24-element single-qubit Clifford 2-design/3-design and Appendix A.1 Local Clifford frame `3^{-|supp|}` (Eq. (48)). Full general-support diagonalization of periodic and open two-local brickwork circuits on `2(k+1)` qubits with arbitrary independent 2-qubit unitary 2-designs: Lemma 5 open transfer recurrence and `open_formula` radical closed form (Eq. (11)), Theorem 1 Eqs. (9)–(11) full-support and run-product factorization for all periodic supports and all idle-endpoint open supports, exact active-endpoint boundary vector corrections (`b_act = (0, 2)` vs. `b_id = (4, 2)`), machine-checked `n = 4` boundary and Fig. 1 circuit-orientation counterexamples (`1/5`, `9/125`, `11/75`, `13/125` vs. `33/625`), and two-sided inverse-frame bounds (Appendix D Eqs. (74)–(79)). Second-moment and variance theory across both routes: Proposition 2 (Eqs. (12)–(13)) via Pauli-invariant ensembles (Local Clifford, periodic brickwork, and open brickwork), Appendix C Lemmas 7–8 (Eqs. (60)–(61), (64), (66), (73)) and Proposition 9 (Eqs. (67)–(72)) using only 2-qubit unitary 3-designs, machine-checked Erratum `e002` counterexamples showing state-dependent centered variance (`3 ≠ 2` for Local Clifford `n = 1` and `5 ≠ 4` for periodic brickwork `n = 2`) while the raw second moment `E[f²] = λ⁻¹` is state-independent, Chebyshev and shared-record median-of-means fresh-copy guarantees with depth-2 two-qubit gate counts (`2(k+1)` periodic, `2k+1` open), and §4 / Appendix D Eqs. (40), (76)–(82) & Fig. 6 (`n = 18`) brickwork-vs.-Local-Clifford comparison thresholds. |

The fixed editions, digests, source locators, and public baseline are recorded in [the batch manifest](workflow/batch.json).

## Obtain the papers

The [batch manifest](workflow/batch.json) is the reading list. Each entry gives the Paper ID, QAtlas registry ID, exact arXiv edition, PDF SHA-256 and source sections. This batch has three papers. Run the following from the repository root with Python 3.11 or newer, Git and internet access. The PDF download needs no QAtlas account.

```sh
python3 -m venv .paper-tools
. .paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python scripts/fetch_papers.py --list
python scripts/fetch_papers.py --download .papers
```

The command runs `qatlas parser <versioned-arxiv-id> -o <directory>` for each paper and checks its original PDF against the manifest before saving it. For example, BrickShad23 uses `2211.09835v2`. Re-running verifies existing files. The [download workflow](.github/workflows/paper-sources.yml) repeats the acquisition on a fresh runner when the list or downloader changes.

To check the QAtlas work IDs or obtain reading Markdown, configure your own registry login once. The registered work ID identifies the paper across editions. Use the verified PDF for equation numbers and proofs.

```sh
qatlas config set server_url https://qatlas.chenzhaoyun.com
qatlas auth login
python scripts/fetch_papers.py --check-registry
qatlas paper get markdown 2211.09835v2 --output .papers/BrickShad23.md
```

## Build and verify

```sh
qatlib-env prepare
qatlib-env run --offline --no-prepare -- lake --wfail build QatlibClassicalShadows.lean
qatlib-env run --offline --no-prepare -- lake --no-build lean verification/BatchConsumer.lean
qatlib-env run --offline --no-prepare -- lake --no-build lean verification/AxiomAudit.lean
```

## Repository workflow

See the [roadmap](https://github.com/Agony5757/QatlibClassicalShadows/issues/1) and [verification ledger](https://github.com/Agony5757/QatlibClassicalShadows/issues/24) for the current short-term plan. The domain Paper records in [metadata/papers](metadata/papers/) report coverage derived from this library. Source editions and the earlier comparative review are in [workflow](workflow/).
