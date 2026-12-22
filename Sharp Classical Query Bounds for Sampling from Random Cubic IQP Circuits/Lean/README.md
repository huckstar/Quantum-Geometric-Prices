# Lean proofs for Sharp Classical Query Bounds for Sampling from Random Cubic IQP Circuits

The main result here is the first transition in Theorem 1, Eq. (5). For a single random cubic layer, the optimal numbers of coefficients that adaptive and nonadaptive samplers can leave unread on every run agree through the two displayed terms. Error is the mean total variation distance after mixing over independent random seeds. The resource counted is the number of distinct coefficient queries. Postprocessing and memory are unrestricted.

| Claim | Lean declaration | Source |
| --- | --- | --- |
| Sharp omission threshold for every fixed tolerance strictly between zero and Δ(1/4) | `GP.Sharp.threshold` | [IQPSharp.lean](GeometricPriceLean/IQPSharp.lean) |
| One-percent specialization | `GP.Sharp.one_percent` | [IQPThresholdResult.lean](GeometricPriceLean/IQPThresholdResult.lean) |
| Matching sampler with one fixed query list per seed | `GP.Sharp.fixed_threshold` | [IQPNonadaptive.lean](GeometricPriceLean/IQPNonadaptive.lean) |
| Vanishing error below the window | `GP.Sharp.limit_zero` | [IQPThresholdLimits.lean](GeometricPriceLean/IQPThresholdLimits.lean) |
| First error plateau through m−2 omissions | `GP.Sharp.limit_quarter` | [IQPPlateauResult.lean](GeometricPriceLean/IQPPlateauResult.lean) |
| Numerical lower bound Δ(1/4) ≥ 0.01302 | `GP.Certificate.uniform_margin` | [IQPCertificate.lean](GeometricPriceLean/IQPCertificate.lean) |

The matching construction draws one coordinate from each of several disjoint blocks. This differs from the manuscript's mask distribution and proves the same asymptotic query bound. The project also contains results for fixed linear sketches and restricted multilayer circuits. Later omission regimes, repeated transitions and the general adaptive parity-query converse remain outside the completed formalization.

## Reproduce the check

Use Git, Python 3.9 or newer, and the elan toolchain manager. From this directory, run

```sh
lake update
lake exe cache get
lake env python3 recheck.py
```

The project pins Lean and mathlib to 4.19.0. The first run requires network access or locally cached dependencies. The checker builds the project modules in a temporary directory with warnings treated as errors, runs [Audit.lean](Audit.lean), then compares the output of [Statements.lean](Statements.lean) with [statements.txt](statements.txt). The audit allows only `propext`, `Classical.choice` and `Quot.sound` in the transitive proof dependencies. See [theorems.tsv](theorems.tsv) for the full declaration index and inspect theorem hypotheses in the source.

## Provenance

The 164 proof modules under [GeometricPriceLean](GeometricPriceLean/) are byte-identical to the IQP sources in the combined v4 verification run. That run compiled all 164 and audited the 1,080 public theorem declarations indexed here. The root imports, audit list and selected statement records have been restricted to this paper. The supplied statement output is the corresponding excerpt of the v4 run. To verify the files in this directory before building, run `sha256sum -c SHA256SUMS`.
