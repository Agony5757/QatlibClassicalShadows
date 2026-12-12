# Qatlib Classical Shadows

An independent Lean 4 repository for the first C03 batch of the Qatlib 10,000-paper plan. It pins the published Qatlib library at `5d52b36c` and uses the existing finite-distribution and brickwork recurrence results through ordinary imports.

| Paper | Scope |
| --- | --- |
| MinCliffMUB24 | Uniform Born law and exact centered moments from complete MUB projectors, including the mixed-state moment and the aligned fidelity variance. |
| EquatStabSh25 | Real phase moments through order six, normalized Born reweighting, an unbiased real-observable matrix estimator, and simultaneous confidence at a two-copy-per-pair budget controlled by the centered Frobenius energy. |
| BrickShad23 | The two-state periodic transfer matrix and two-sided bounds for the inverse periodic frame factor with full brick support. |

The fixed editions, digests, source locators, and public baseline are recorded in [the batch manifest](workflow/batch.json).

## Build and verify

```sh
qatlib-env prepare
qatlib-env run --offline --no-prepare -- lake --wfail build \
  QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds \
  QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer \
  QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence \
  QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw \
  QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance \
  QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction \
  QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments \
  QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
qatlib-env run --offline --no-prepare -- lake --no-build lean verification/BatchConsumer.lean
qatlib-env run --offline --no-prepare -- lake --no-build lean verification/AxiomAudit.lean
```

## Repository workflow

See the [roadmap](https://github.com/Agony5757/QatlibClassicalShadows/issues/1) and [verification ledger](https://github.com/Agony5757/QatlibClassicalShadows/issues/3) for the current short-term plan. The domain Paper records in [metadata/papers](metadata/papers/) report coverage derived from this library. Source editions and the earlier comparative review are in [workflow](workflow/).
