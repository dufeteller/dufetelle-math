# Imports and compatibility

For exploration, use the `DufetelleMath` aggregate. For a proof or a lean client
dependency, prefer the direct module listed in the [scientific catalogue](../science/CATALOGUE.md).
For the full set of disciplinary entries see the [mathematical map](../AI/MATHEMATICAL_MAP.md).
The [migration guide](MIGRATION_2.0.md) records the historical and focused imports.


Import the defining module when you need a single result. The grouped
foundations `Foundations.Analysis`, `Foundations.MeasureTheory`, and
`Foundations.Probability` expose their domains without loading the LSV
application. The top-level `Foundations` imports these groups.
The top-level `LSV` remains available for projects that use its broad interface.

| Use | Recommended Lean import |
| --- | --- |
| [Calibrated weak existence on an open interval](OPEN_INTERVAL.md) | `LSV.Interval.GeneralTheorem` |
| [V5 weighted estimates and conditional optimization](CALIBRATION_V5.md) | `LSV.Calibration.V5.Analysis` |
| [V5 weak and strong existence under (H)](CALIBRATION_V5.md) | `LSV.Calibration.V5.Theorem` |
| [V5 existence for rescaled interval models](CALIBRATION_V5.md) | `LSV.Calibration.V5.Existence` |
| [Complete V5 interface](CALIBRATION_V5.md) | `LSV.Calibration.V5` |
| [CIR boundary and mass compensation](CALIBRATION_CIR.md) | `LSV.Calibration.CIR` |
| [Local log conditional moment](EXISTENCE_FORTE.md) | `LSV.Autonomous.Selection` |
| [Strong realization on an open interval](EXISTENCE_FORTE.md) | `LSV.Autonomous.GeneralTheorem` |
| [Positive multiplicative factor](EXISTENCE_FORTE.md) | `LSV.Autonomous.Application` |
| Finite discrete Gronwall | `Foundations.Analysis.DiscreteGronwall` |
| Brownian restart at a deterministic time | `DufetelleMath.StochasticCalculus.DeterministicRestart` |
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

Historical module imports still resolve. Update references to renamed results
to their one official name. For example, after importing
`Foundations.Analysis.DiscreteGronwall`, write
`DufetelleMath.Analysis.finite_discrete_gronwall_exp`. The module path controls
what Lean loads, and the namespace determines the declaration name.
The [rename manifest](../verification/declaration-renames.json) lists the
former spellings, current names and defining modules.

For the coupled existence theorem, the entry point in `LSV.MainTheorems`
provides the versions with the strict density property.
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
