# DufetelleMath

DufetelleMath is a Lean 4 library for analysis, measure theory, probability and
stochastic calculus. Its main application is weak existence and exact
calibration for local stochastic volatility (LSV) models.

## Main results

| Result | Lean import | Scope |
| --- | --- | --- |
| Real-valued factor (G0 class) | `LSV.MainTheorems.CalibratedWeakExistence` | [G0 assumptions and conclusions](docs/G0_FORMAL_SCOPE.md) |
| Positive CIR factor (Heston–LSV) | `LSV.MainTheorems.HestonCalibratedWeakExistence` | [Heston assumptions and conclusions](docs/HESTON_FORMAL_SCOPE.md) |

Both theorems identify the log-price marginal at each time with that of the
scalar local-volatility diffusion and establish regularity on the constructed
law. Each has a general-law statement and a point-initial specialization.

## Organization

- [Foundations](Foundations.lean) covers weak differentiation, entropy, weighted
  convergence, conditional laws, tightness and martingales.
- [LSV](LSV.lean) collects the model development. The scalar and periodic
  constructions, conditioning, compactness and stochastic reconstruction
  support the two theorem entry points.
- [Examples](Examples.lean) contains compiled uses of the library, including the
  Heston regularity range. [Verification](verification/README.md) describes the
  build and audits.

See the [mathematical map](docs/README.md), [import guide](docs/IMPORTS.md) and
[scientific catalogue](FORMALIZED_RESULTS_CATALOG.md). The [development guide](docs/DEVELOPMENT.md)
locates the optional research modules and explains the historical import paths.
[Release 1.0.0 API documentation](https://dufeteller.github.io/dufetelle-math/)

## Build and verify

Install Git, Python 3 and Elan. The [toolchain](lean-toolchain) and
[Lake manifest](lake-manifest.json) pin Lean and its dependencies.

```sh
./scripts/bootstrap.sh
lake exe cache get
lake build
./scripts/verify.sh
```

The Mathlib cache is optional. To use the library from another Lean project
with the same toolchain, add the dependency below and run `lake update`.
Choose a commit SHA in place of `main` for a reproducible build.

```toml
[[require]]
name = "DufetelleMath"
git = "https://github.com/dufeteller/dufetelle-math.git"
rev = "main"
```

## Citation and licence

[CITATION.cff](CITATION.cff) describes release 1.0.0
([version DOI](https://doi.org/10.5281/zenodo.24694796),
[concept DOI](https://doi.org/10.5281/zenodo.24694795)).
[Companion book](https://doi.org/10.5281/zenodo.23647895) ·
[Research manuscript](https://doi.org/10.5281/zenodo.23594980)

Original material by Romain Dufetelle is distributed under
[CC BY 4.0](LICENSE). The vendored fixed-point proofs retain their
[MIT licence and attribution](LICENSE-NOTICE.md).
[Contribution guide](CONTRIBUTING.md)
