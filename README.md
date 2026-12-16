# Classical shadows and randomized measurements

[简体中文](README.zh.md) · [Plan #1](https://github.com/quantum-atlas-ai/QatlibClassicalShadows/issues/1) · [Ledger #24](https://github.com/quantum-atlas-ai/QatlibClassicalShadows/issues/24) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

This library covers classical shadow estimation, brickwork circuits and randomized measurements. The [paper index](metadata/papers.json) contains 12 records. Some cover selected results only. Each record describes its scope and open obligations.

We formalize original research papers. Reviews, surveys, tutorials, lecture notes and textbooks help locate primary sources. They remain available for citation and do not count as new formalization targets.

Build this domain library independently. Qatlib provides common definitions, algorithm interfaces and Zoo papers. Domain-specific results and their evidence live here. Consult Metadata for references without installing other domain repositories. [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates) are available separately.

The [version lock](workflow/baseline.json) pairs Qatlib v2026.12.10 with Metadata v2026.12.10 (schema v4).

## Using a result

Install [elan](https://github.com/leanprover/elan) and work in the repository root. Use the pinned [Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json). The only direct package dependency is [Qatlib](https://github.com/quantum-atlas-ai/qatlib). Use [qatlib-env](https://quantum-atlas-ai.github.io/qatlib-tools/) for local Lean and Lake commands.

```sh
python3 -B scripts/check.py plan --target QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
qatlib-env run --no-prepare -- python3 -B scripts/check.py cache --target QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
qatlib-env run -- lake build +QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
```

```lean
import QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
```

[Consumer example](verification/BrickFrameConsumer.lean) · In the periodic model of BrickShad23 the two- and four-qubit examples have unnormalized traces of 60 and 4,752.

## Pinned papers

The [source roster](workflow/batch.json) records the selected editions. From the repository root, use Python 3.11 or later to list and download the same selection. The downloader verifies SHA-256 digests.

```sh
python3 -m venv ../QatlibClassicalShadows-paper-tools
. ../QatlibClassicalShadows-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibClassicalShadows-papers
```

## Full verification

The first build also prepares locked upstream dependencies. For library-wide verification, use the commands below. The full set of checks is in [GitHub Actions](.github/workflows/verify.yml).

```sh
python3 -B scripts/check.py lint
qatlib-env run --no-prepare -- python3 -B scripts/check.py cache
qatlib-env run -- lake build
qatlib-env run -- python3 -B scripts/check.py audit
qatlib-env run -- lake --no-build lean verification/BrickFrameConsumer.lean
```

[Upstream pins](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
