# Reading DufetelleMath

Use the [scientific catalogue](../science/CATALOGUE.md) for precise
statements across disciplines, the [architecture](../ARCHITECTURE.md)
for dependency decisions and the [AI guide](../AI/README.md) for
machine-readable lookup. Generate complete local API documentation with
`python3 scripts/build_documentation.py` from the repository root.
It writes the local reference below `docbuild/.lake/build/doc`.


## Choose a reading path

- **Read the mathematical statements.** Each guide gives the coefficient and
  initial-law assumptions, the conclusions proved in Lean and the proof route.
  [G0](G0_FORMAL_SCOPE.md) · [Heston–LSV](HESTON_FORMAL_SCOPE.md) ·
  [Positive factors](POSITIVE_FACTOR_FORMAL_SCOPE.md) ·
  [Strong realization on an open interval](EXISTENCE_FORTE.md) ·
  [Relative variance and weighted estimates (V5)](CALIBRATION_V5.md) ·
  [CIR on the closed half-line](CALIBRATION_CIR.md)
- **Reuse a theorem.** Start with the minimal example and the selected
  results table. The import guide gives the module to use.
  [Minimal Lean example](../README.md#reuse-a-result-in-lean) ·
  [Selected results](../FORMALIZED_RESULTS_CATALOG.md#selected-results) ·
  [Import guide](IMPORTS.md)
- **Explore the source.** Move from a mathematical topic to its implementation
  or a compiled example using the table below. The searchable API includes
  full signatures and declaration links.
  [API reference for release 1.0.0](https://dufeteller.github.io/dufetelle-math/) ·
  [Generate the API for this checkout](../docbuild/README.md)

## Topics and examples

| Domain | What to read | Compiled examples |
| --- | --- | --- |
| Measure theory and functional analysis | [Weighted convergence](../Foundations/MeasureTheory/WeightedProducts.lean), [density roots](../Foundations/MeasureTheory/DensityRoots.lean), [Lp duality](../Foundations/MeasureTheory/LpDuality/Representation.lean) | [Mean-square convergence](../Examples/ReusableResults.lean#L24) |
| Weak differentiation and time regularity | [Whole-space regularity](../LSV/Analysis/WholeSpaceRegularity.lean), [entropy and compactness](../LSV/Time/EntropyAndCompactness.lean), [Volterra comparison](../Foundations/Analysis/VolterraComparison.lean) | [Absolute continuity](../Examples/ReusableResults.lean#L19) |
| Probability and stochastic calculus | [Probability foundations](../Foundations/Probability.lean), [Lévy characterization](../LSV/Probability/LevyCharacterization.lean) | [Martingales](../Examples/ReusableResults.lean#L44) |
| Conditioning and calibration | [Conditional law transport](../Foundations/MeasureTheory/ConditionalLaw.lean), [calibrated flux](../LSV/Calibration/ConditioningAndFlux.lean) | [Conditioning under a pushforward](../Examples/ReusableResults.lean#L32) |
| Scalar diffusions and equations | [Scalar target diffusion and Fokker–Planck uniqueness](../LSV/Scalar/TargetDiffusion.lean) | [Nonconstant local variance](../Examples/VariableLocalVariance.lean) |
| Periodic constructions | [Periodic weak existence](../LSV/Periodic/WeakExistence.lean) | [Continuous periodic law](../Examples/PeriodicCurve.lean) |
| Coupled local stochastic volatility | [Calibrated weak existence](../LSV/MainTheorems/CalibratedWeakExistence.lean) | [Constant coefficients](../Examples/ConstantCoefficients.lean) and [sinusoidal variance](../Examples/VariableLocalVariance.lean) |
| Heston–LSV | [Calibrated weak existence with a CIR factor](HESTON_FORMAL_SCOPE.md) | [CIR ratios and root regularity](../Examples/Heston.lean) |

The scalar diffusion supplies the target marginal. The finite periodic
construction, entropy estimates and compactness produce limiting density
curves and identify the nonlinear flux. Coordinate martingales and their
brackets supply the Brownian drivers on the constructed law.
[Formal scope of the construction](G0_FORMAL_SCOPE.md)

The [scientific catalogue](../FORMALIZED_RESULTS_CATALOG.md) gives precise
hypotheses and conclusions. The [declaration index](../FORMALIZED_DECLARATIONS.csv)
locates individual declarations. The [import guide](IMPORTS.md), [glossary](GLOSSARY.md)
and [Mathlib comparison](MATHLIB_CANDIDATES.md) support reuse.

Run `lake build Examples` for all examples. Generate the
[API reference](../docbuild/README.md) to search statements and follow
dependencies, source links and citations.
