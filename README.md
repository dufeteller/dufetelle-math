# DufetelleMath — A Formal Mathematics Library in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24694795.svg)](https://doi.org/10.5281/zenodo.24694795)

[Official website](https://dufetelle.com) · [API documentation](https://dufeteller.github.io/dufetelle-math/) · [Scientific guide](https://dufeteller.github.io/dufetelle-math/LSV/Guide.html) · [Release 1.0.0](https://github.com/dufeteller/dufetelle-math/releases/tag/v1.0.0)

Cite version **1.0.0** with DOI [10.5281/zenodo.24694796](https://doi.org/10.5281/zenodo.24694796). The concept DOI [10.5281/zenodo.24694795](https://doi.org/10.5281/zenodo.24694795) identifies the library across versions. See [CITATION.cff](CITATION.cff).


DufetelleMath formalizes results in analysis, measure theory, probability and
stochastic analysis. Its local stochastic volatility (LSV) development proves
calibrated weak existence for the real-factor G0 coefficient class.

## Mathematics

- **Analysis and measure theory.** Weak differentiation, entropy estimates, strong
  convergence of density roots, weighted products, and duality in `Lp`.
- **Probability and stochastic analysis.** Transport of conditional expectations,
  tightness, localization, martingale criteria, and Lévy's characterization.
- **Diffusions and local stochastic volatility.** The scalar target diffusion
  and its Fokker–Planck equation, periodic weak existence, and calibrated
  weak existence for the coupled system.

The main G0 theorems are
`LSV.OriginalLSVCoefficientValues.calibrated_weak_existence` and its
deterministic-initial-state specialization `calibrated_weak_existence_point`.
They give exact scalar-marginal calibration at every time and a strictly
positive log-price density at positive times on the constructed solution law.
The general initial law requires exponential price and factor moments.
[Hypotheses, conclusions, and scope](docs/G0_FORMAL_SCOPE.md)

## Build and verify

Use the Lean version in [lean-toolchain](lean-toolchain). To build this repository
with Git, Python 3 and `elan` installed, run:

```sh
./scripts/bootstrap.sh
lake exe cache get
lake build
./scripts/verify.sh
```

Lake installs the Git dependencies at the revisions recorded in
[lake-manifest.json](lake-manifest.json). The cache command is optional when
building Mathlib from source.

To use the library in a Lean project with the same toolchain, add this
dependency to its `lakefile.toml` and run `lake update` and `lake build`.

```toml
[[require]]
name = "DufetelleMath"
git = "https://github.com/dufeteller/dufetelle-math.git"
rev = "v1.0.0"
```

## Use and navigate

The `Foundations` library is independent of the LSV application. Import its
individual modules to use results with a smaller set of dependencies.
The `LSV` library contains the model constructions and theorem entry points.
Historical imports and declaration names retain their established spelling.

```lean
import Foundations.FiniteSums

open scoped BigOperators

example {n : ℕ} (f : Fin (n + 1) → ℤ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 :=
  LSV.sum_fin_successor_sub f
```

- [Mathematical map and compiled examples](docs/README.md)
- [Scientific catalogue](FORMALIZED_RESULTS_CATALOG.md)
- [Imports and compatibility](docs/IMPORTS.md)
- [Searchable API documentation and generation instructions](docbuild/README.md)
- [Verification guarantees](verification/README.md)

## Cite and contribute

Use [CITATION.cff](CITATION.cff) to cite the library.
[Companion book](https://doi.org/10.5281/zenodo.23647895) ·
[Research manuscript](https://doi.org/10.5281/zenodo.23594980)

Original material by Romain Dufetelle is licensed under CC BY 4.0.
The vendored fixed-point proofs by harfe retain their MIT licence.
[Licence](LICENSE) · [Third-party notices](LICENSE-NOTICE.md) ·
[Provenance](third_party/fixed-point-theorems/PROVENANCE.md)

See the [contribution guide](CONTRIBUTING.md) for mathematical, documentation,
and compatibility requirements.

## Continuous integration

Lean verification builds the library and runs all existing checks in `scripts/verify.sh`, independently of doc-gen4. Documentation generation is a separate manual workflow. Documentation deployment verifies the checksums of the previously qualified static documentation on `docs-v1.0.0` and publishes it without rebuilding it. Historical workflow results remain available in GitHub Actions.
