# DufetelleMath

DufetelleMath is a Lean 4 library for analysis, measure theory, probability and
stochastic calculus. Its main application is weak existence and exact
calibration for local stochastic volatility (LSV) models.

## Start here

| I want to… | Where to start |
| --- | --- |
| Understand the LSV theorems | [Models, hypotheses and conclusions](#lsv-theorems) |
| Use a result in my own Lean proof | [A minimal Lean example](#reuse-a-result-in-lean) and the [import guide](docs/IMPORTS.md) |
| Follow the proof of calibrated weak existence | [Proof routes for the LSV models](#follow-the-proofs) |

## LSV theorems

| Model | What Lean proves | Mathematical guide |
| --- | --- | --- |
| G0, with a real-valued factor | Calibrated weak existence, a strictly positive log-price density for positive times, and Sobolev regularity of occupation density roots for $1<r<2$ | [G0 assumptions and conclusions](docs/G0_FORMAL_SCOPE.md) |
| Heston–LSV, with a positive CIR factor | Calibrated weak existence for the strict Feller ratio $\nu>1$, and Sobolev regularity of occupation density roots for $1<r<2\nu/(1+\nu)$ | [Heston assumptions and conclusions](docs/HESTON_FORMAL_SCOPE.md) |
| Positive factors under (P1)–(P4) | Calibrated weak existence with state-dependent correlation and Sobolev regularity of occupation density roots for $1<r<2\nu/(\nu+g_*)$, where $g_*=\max(1,\gamma+\omega)$ | [Positive-factor assumptions and conclusions](docs/POSITIVE_FACTOR_FORMAL_SCOPE.md) |

Exact calibration means that the log-price law equals the scalar
local-volatility law at every time. The three branches accept joint initial
laws. G0 and Heston also expose dedicated deterministic-initial-state
theorems. The general positive-factor branch uses the initial moment
assumptions of §14.1.1.

[Quantitative estimates for calibrated fluxes](FORMALIZED_RESULTS_CATALOG.md#quantitative-estimates-for-calibrated-fluxes) cover stability, denominator regularisation and price convolution under the hypotheses of §16.1.

## Reuse a result in Lean

Import the module that defines the theorem. The following example from
[ReusableResults.lean](Examples/ReusableResults.lean#L19) applies the
absolute continuity result to the exponential of a function.

```lean
import Foundations.Analysis.AbsolutelyContinuousExp

open LSV

#check absolutelyContinuous_exp

example {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b :=
  absolutelyContinuous_exp hf
```

[Selected results and their imports](FORMALIZED_RESULTS_CATALOG.md#selected-results) ·
[Full catalogue by topic](FORMALIZED_RESULTS_CATALOG.md#contents) ·
[Release 1.0.0 API reference](https://dufeteller.github.io/dufetelle-math/)

## Follow the proofs

The [G0 proof route](docs/G0_FORMAL_SCOPE.md#proof-structure) starts from
the scalar target diffusion and constructs a joint probability law.
The [Heston proof route](docs/HESTON_FORMAL_SCOPE.md#proof-structure)
includes the estimates needed for the square-root factor. Start with the
[constant-coefficient example](Examples/ConstantCoefficients.lean#L91)
for a G0 application or the [Heston example](Examples/Heston.lean#L38)
for an explicit regularity exponent.

The [positive-factor proof route](docs/POSITIVE_FACTOR_FORMAL_SCOPE.md#proof-structure)
relates (M1)–(M5) to the construction of the physical generator on a single
limiting law.

The [reading guide](docs/README.md) connects related results and examples.
The [development guide](docs/DEVELOPMENT.md) explains the module structure
and historical import paths.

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
