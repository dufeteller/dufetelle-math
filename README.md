# DufetelleMath

DufetelleMath formalizes reusable mathematics in Lean 4 and applies it to
stochastic differential equations, forward equations and calibrated
stochastic models. It builds on Mathlib’s measures, probability spaces,
function spaces and integration theory. The project maintains its own
mathematical interfaces, checked proofs and scientific documentation.

**Version 2.5.0:** [release notes](docs/RELEASE_2.5.0.md) ·
[Previous 2.4.0 release](https://github.com/dufeteller/dufetelle-math/releases/tag/v2.4.0) ·
[Version 2.0.0 API reference](https://dufeteller.github.io/dufetelle-math/)

## Start here

| I want to… | Where to start |
| --- | --- |
| Browse the mathematics | [Scientific catalogue](science/CATALOGUE.md) and [disciplinary map](AI/MATHEMATICAL_MAP.md) |
| Use a Lean theorem | [Minimal example](#reuse-a-result-in-lean) and [import guide](docs/IMPORTS.md) |
| Understand the calibrated models | [Model assumptions and conclusions](#lsv-theorems) |
| Find a numbered result from the LSV calibration papers | [French and English statements mapped to Lean proofs](docs/RESULTATS_CALIBRATION.md) |
| Explore Recalibration LSV V13 | [Scope of §19.1](docs/RECALIBRATION_V13.md) and [580 results by section](docs/RECALIBRATION_V13_RESULTS.tsv) |
| Retrieve and verify results from an assistant | [Local knowledge interface](AI/README.md) |
| Migrate an existing proof | [Compatibility and migration](docs/MIGRATION_2.0.md) |

## Reusable mathematics

- **Analysis and measure theory.** Mixed Sobolev closure for interval sections,
  strong convergence of density roots and unbounded weighted products.
- **Probability and stochastic calculus.** Continuous-path tightness, Brownian
  characterization and martingale identities, filtration and integral restart.
- **Differential equations.** Local scalar path comparisons and uniqueness of
  scalar distributional forward curves. On periodic domains, the library
  formalizes marginal-preserving flux coercivity and relative entropy comparison.
- **Numerical analysis.** Covariance factorization, strong stability for smooth
  scalar approximations and entropy admissibility of selected Fourier limits.

The [architecture charter](ARCHITECTURE.md) defines the dependency rules.
The [2.0 audit](docs/V2_AUDIT.md) records the verified scope and import measurements.
The [contribution candidates](docs/MATHLIB_CANDIDATES.md) identify generic
results that may be useful to Mathlib.

## LSV theorems

| Model | What Lean proves | Mathematical guide |
| --- | --- | --- |
| General open interval | One calibrated weak solution for full-state coefficients under a time-dependent Lyapunov bound, with pathwise confinement and two simultaneous Sobolev estimates on the full plane | [Open-interval theorem](docs/OPEN_INTERVAL.md) |
| Relative variance and weighted calibration (V5) | Exact weak calibration under a spatially Lipschitz target, Sobolev estimates and strong realization at the selected law for an autonomous factor. Heston, 3/2, mixed 4/2, lognormal SABR, one-factor Bergomi, Jacobi and equality of European call prices across calibrated models. | [V5 scope and proofs](docs/CALIBRATION_V5.md) |
| CIR on the closed half-line | Weak existence and exact calibration with zero boundary occupation, including starts at zero. Theorem 1(i) gives calibrated weak paths, joint occupation density and a true price martingale with only a first initial factor moment and Borel correlation. Weighted root derivatives (1.3), unweighted strip bounds (1.4) and strong realization under (T), the spatial Hölder hypothesis of Theorem 2(ii), either weak derivative bound of Corollary 1 or the flux criterion (6.3). Uniqueness for calibrated solutions with the same conditional mean under (6) or (78). Strong calibration for every $\nu>0$ with a finite initial factor moment of order $b>\max(3,1+1/\nu)$, or when $1/b+1/\nu<1$ with finite initial factor moment of order $b>1$. Strong realization and fixed-mean comparison under weighted energy and (C) or conditional mass decay (8.5) on each strip. Theorem 4 under (M), including strong compactness, limiting energy and a strong realization of the selected law. Section 10.6 lowers the inverse exponent threshold from two to one under (10.16). | [CIR results](docs/CALIBRATION_CIR.md) |
| Autonomous factor on an open interval | Strong realization of the selected calibrated law for two prescribed Brownian drivers under pathwise uniqueness of the factor equation. The variance may depend on price. | [Strong realization](docs/EXISTENCE_FORTE.md) |
| G0, with a real-valued factor | Calibrated weak existence, a strictly positive log-price density for positive times, and Sobolev regularity of occupation density roots for $1<r<2$ | [G0 assumptions and conclusions](docs/G0_FORMAL_SCOPE.md) |
| Heston–LSV, with a positive CIR factor | Calibrated weak existence for the strict Feller ratio $\nu>1$, and Sobolev regularity of occupation density roots for $1<r<2\nu/(1+\nu)$ | [Heston assumptions and conclusions](docs/HESTON_FORMAL_SCOPE.md) |
| Positive factors under (P1)–(P4) | Calibrated weak existence with state-dependent correlation and Sobolev regularity of occupation density roots for $1<r<2\nu/(\nu+g_*)$, where $g_*=\max(1,\gamma+\omega)$ | [Positive-factor assumptions and conclusions](docs/POSITIVE_FACTOR_FORMAL_SCOPE.md) |

Exact calibration means that the log-price law equals the scalar
local-volatility law at every time. These results accept joint initial
laws. The earlier real and positive profiles also provide a strong realization of
their selected weak law, preserving its conditional moment and price
marginals. The fixed-moment law comparison establishes equality of path
distributions in its prescribed marginal class. The nonlinear comparisons
cover the certified regular or entropy classes on periodic domains.

Version 2.5.0 integrates 580 selected scientific catalogue entries from
Recalibration LSV V13 (572 theorems and 8 definitions), bringing the curated
catalogue to 774 entries. Import `DufetelleMath.MathematicalFinance.RecalibrationV13`
for the common entry point, or use the module in each [catalogue entry](docs/RECALIBRATION_V13.md).
The selection is not a claim that the entire V13 manuscript has been formalized.

Version 2.4.0 added [general LSV calibration](docs/CALIBRATION_V5.md)
and [CIR calibration without the Feller condition](docs/CALIBRATION_CIR.md).
The [result guide](docs/RESULTATS_CALIBRATION.md) connects the numbered
results in four texts to their Lean declarations. Use
`import LSV.Calibration.V5` or `import LSV.Calibration.CIR` for these results.

Version 2.3.0 added a [second proof of calibrated weak existence](docs/PREUVE_DIRECTE.md)
and proved local Sobolev regularity of the log conditional moment at positive
times. The [strong realization theorem](docs/EXISTENCE_FORTE.md) preserves
the selected path law, including its true price martingale and calibration
at every maturity. The comparison uses the same law for both copies.
Uniqueness among different nonlinear laws remains open in this setting.

Version 2.2.0 introduced [three corollaries](docs/INTERVAL_COROLLARIES.md)
of the open-interval theorem of v2.1.0. They cover full-state real factors,
positive factors under a local Feller bound and Heston–LSV with
time-dependent parameters. Use `import LSV.Corollaries` to access all
three. The earlier proofs remain available unchanged.

[Guide en français](docs/COROLLAIRES.md) ·
[Two-regime Heston example](verification/DeuxRegimes.lean) ·
[Compatibility check](verification/Coexistence.lean)

The [scientific limitations](AI/LIMITATIONS.md) describe the scope of each
comparison and the open whole-space nonlinear uniqueness problem. See also
the [quantitative estimates for calibrated fluxes](FORMALIZED_RESULTS_CATALOG.md#quantitative-estimates-for-calibrated-fluxes).

## Reuse a result in Lean

Import the module that defines the theorem. The following example from
[ReusableResults.lean](Examples/ReusableResults.lean#L29) applies the
absolute continuity result to the exponential of a function.

```lean
import Foundations.Analysis.AbsolutelyContinuousExp

#check DufetelleMath.Analysis.absolutelyContinuous_exp

example {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b :=
  DufetelleMath.Analysis.absolutelyContinuous_exp hf
```

[Selected results and their imports](FORMALIZED_RESULTS_CATALOG.md#selected-results) ·
[Full catalogue by topic](FORMALIZED_RESULTS_CATALOG.md#contents) ·
[Version 2.0.0 API reference](https://dufeteller.github.io/dufetelle-math/)

## Follow the proofs

The [open-interval proof](docs/OPEN_INTERVAL.md#proof-route) constructs a joint
law from conditional densities, then realizes the equation on continuous paths.
A [second proof of the same statement](docs/PREUVE_DIRECTE.md) starts the
moment equations at zero and uses compact tests on the entire plane.
Import `LSV.Direct` and use `LSV.Interval.Direct.calibrated_weak_existence`.

The [strong realization proof](docs/EXISTENCE_FORTE.md) controls the spatial
logarithmic derivative of the conditional moment. If the factor is autonomous
and pathwise unique for both drivers, a single Borel map realizes the selected
law on every admissible input space. The variance may still depend on price.
Import `LSV.Autonomous` and use `LSV.Interval.calibrated_strong_existence`.

The [G0 proof route](docs/G0_FORMAL_SCOPE.md#proof-structure) starts from
the scalar target diffusion and constructs a joint probability law.
The [Heston proof route](docs/HESTON_FORMAL_SCOPE.md#proof-structure)
includes the estimates needed for the square-root factor. Start with the
[constant-coefficient example](Examples/ConstantCoefficients.lean#L101)
for a G0 application or the [Heston example](Examples/Heston.lean#L48)
for an explicit regularity exponent.

The [positive-factor proof route](docs/POSITIVE_FACTOR_FORMAL_SCOPE.md#proof-structure)
relates (M1)–(M5) to the construction of the physical generator on a single
limiting law.

The [reading guide](docs/README.md) connects related results and examples.
The [development guide](docs/DEVELOPMENT.md) explains the module structure
and historical import paths.

## Build and verify

Install Git, Python 3.11 or later and Elan. The [toolchain](lean-toolchain) and
[Lake manifest](lake-manifest.json) pin Lean and its dependencies. The source
ZIP supports the build. For the full verification script, use a Git checkout
so the audit can read the commit and the list of tracked files.

After publication of the v2.5.0 tag, use the following reproducible checkout.
Before publication, use the exact verified candidate commit instead.

```sh
git clone --branch v2.5.0 https://github.com/dufeteller/dufetelle-math.git
cd dufetelle-math
./scripts/bootstrap.sh
lake exe cache get
lake build
./scripts/verify.sh
```

The Mathlib cache accelerates a clean build. The Lean inventory checks all
configured modules and audits transitive axioms using the standard list
`propext`, `Classical.choice` and `Quot.sound`.

Generate a local API reference with `python3 scripts/build_documentation.py`.
The [documentation notes](docs/README.md) give the entry paths.

Once the v2.5.0 tag is published, to use DufetelleMath 2.5.0 in another Lean project with the same toolchain,
add this dependency to `lakefile.toml` and run `lake update`.

```toml
[[require]]
name = "DufetelleMath"
git = "https://github.com/dufeteller/dufetelle-math.git"
rev = "v2.5.0"
```

## Citation and licence

For code reuse, cite Romain Dufetelle, *DufetelleMath*, with the exact release
or commit used. To identify the paper behind a result, run
`python3 scripts/math_search.py cite dfm.calibration.weak-v5`.
See [result citations](science/BIBLIOGRAPHY.md) and
[download BibTeX](science/DufetelleMath.bib).

[CITATION.cff](CITATION.cff) describes version 2.5.0. Until a version-specific
Zenodo record is assigned, cite the exact Git release or commit and the concept DOI.
The [2.4.0 record](https://doi.org/10.5281/zenodo.25682936) is for that earlier version only. Earlier releases have
their own Zenodo records, including [2.3.0](https://doi.org/10.5281/zenodo.25446612), [2.0.0](https://zenodo.org/records/24922730)
(DOI `10.5281/zenodo.24922730`) and [1.0.0](https://doi.org/10.5281/zenodo.24694796).
Use the [concept DOI](https://doi.org/10.5281/zenodo.24694795) to refer to the project across releases.
[Companion book](https://doi.org/10.5281/zenodo.23647895) ·
[Research manuscript](https://doi.org/10.5281/zenodo.23594980)

Original material by Romain Dufetelle is distributed under
[CC BY 4.0](LICENSE). The vendored fixed-point proofs retain their
[MIT licence and attribution](LICENSE-NOTICE.md).
[Contribution guide](CONTRIBUTING.md)
