# Imports and compatibility

Import the defining module when you need a single result. The grouped
foundations `Foundations.Analysis`, `Foundations.MeasureTheory`, and
`Foundations.Probability` expose their domains without loading the LSV
application. The top-level `Foundations` imports these groups.
The top-level `LSV` remains available for projects that use its broad interface.

| Use | Recommended Lean import |
| --- | --- |
| Weighted product convergence | `Foundations.MeasureTheory.WeightedProducts` |
| Calibrated flux when the limit marginal may vanish | `Foundations.MeasureTheory.CalibratedFluxConvergence` |
| Strong convergence of all density roots | `Foundations.MeasureTheory.DensityRoots` |
| Transport of conditional expectation | `Foundations.MeasureTheory.ConditionalLaw` |
| Scaling the conditional mean and its ratio | `Foundations.MeasureTheory.ConditionalScaling` |
| Duality on finite and general measure spaces | `Foundations.MeasureTheory.LpDuality.Representation` |
| Generalized finite-grid telescoping | `Foundations.FiniteSums` |
| Approximation and tightness | `Foundations.Probability.Tightness` |
| Nonnegative local martingales | `Foundations.Probability.NonnegativeLocalMartingale` |
| Weak differentiation on the plane | `Foundations.Analysis.PlanarWeakTests` or `Foundations.Analysis.WeakProductRule` |
| Weighted weak derivatives under strong limits | `Foundations.Analysis.WeightedDerivativeStrongLimit` |
| Sobolev transport under exponentiation and extension by zero | `LSV.Analysis.ExponentialSobolevTransport` |
| Whole-space regularity of the constructed law | `LSV.Analysis.WholeSpaceRegularity` |
| BV entropy and compactness | `LSV.Time.EntropyAndCompactness` |
| Conditional expectation and calibrated flux for the model | `LSV.Calibration.ConditioningAndFlux` |
| Stability, denominator regularisation and price convolution of calibrated fluxes | `LSV.Calibration.FluxEstimates` |
| Scalar existence, uniqueness and density identification | `LSV.Scalar.TargetDiffusion` |
| Periodic weak existence | `LSV.Periodic.WeakExistence` |
| General and point-initial calibrated weak existence (G0) | `LSV.MainTheorems.CalibratedWeakExistence` |
| Positive-time and integrated CIR inverse moments | `LSV.Heston.CIR.InverseMomentOccupation` |
| Vanishing CIR log-coefficient defect with positive initial factor | `LSV.Heston.CIR.DefectWithoutInitialInverse` |
| Heston approximation path tightness from one inverse moment | `LSV.Heston.Limits.PathTightness` |
| General and point-initial Heston–LSV | `LSV.MainTheorems.HestonCalibratedWeakExistence` |
| Positive factors under (P1)–(P4) | `LSV.MainTheorems.PositiveFactorCalibratedWeakExistence` |

## Migrating existing clients

Existing imports and public names continue to resolve. An application that
formerly imported `LSV.WeightedProducts`, `LSV.DensityRootStrongConvergence`,
or `LSV.TightnessUniformApproximation` can use the corresponding foundation
module in the table when it only needs the generic theorem. Keep explicit imports
for other declarations previously inherited through the historical module.

Foundational declarations retain their established `LSV` namespace. The module
path determines the imports; the namespace determines how Lean resolves the
declaration name. For the coupled existence theorem, use the entry point in
`LSV.MainTheorems` to obtain the versions with the strict density property.
The original declarations remain available at their historical names and paths.
[Statement comparison and scope](G0_FORMAL_SCOPE.md)

The earlier Heston paths `LSV.Heston.Steps.*` and `LSV.Heston.Preparation.*`
remain available. The [development map](DEVELOPMENT.md) describes their new
organization.

## Module boundaries

Foundation modules depend on Lean, Mathlib and other foundations. In the
application, lower-level analytic and probabilistic constructions support the
coefficient-specific `LSV.Classical` modules. The theorem entry points group
the finished interfaces. Examples are clients. `VerificationImports` gathers
audit modules for the verifier and API renderer.
