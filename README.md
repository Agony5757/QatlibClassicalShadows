# Qatlib Classical Shadows

An independent Lean 4 repository for the first C03 batch of the Qatlib 10,000-paper plan. It pins the published Qatlib library at `5d52b36c` and uses the existing finite-distribution and brickwork recurrence results through ordinary imports.

| Paper | Scope |
| --- | --- |
| MinCliffMUB24 | Uniform MUB shadow moments and a finite lower bound on centered variance under a common overlap and a mean-square bound. |
| EquatStabSh25 | Independent paired scores, exact copy accounting, and simultaneous median confidence given marginal mean and variance certificates. |
| BrickShad23 | Positivity and two-sided bounds for the inverse periodic frame factor with full brick support. |

The fixed editions, digests, source locators, and public baseline are recorded in [the batch manifest](workflow/batch.json).

## Build and verify

```sh
qatlib-env prepare
qatlib-env run --offline --no-prepare -- lake --wfail build \
  QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds \
  QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence \
  QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments
qatlib-env run --offline --no-prepare -- lake --no-build lean verification/BatchConsumer.lean
qatlib-env run --offline --no-prepare -- lake --no-build lean verification/AxiomAudit.lean
```
