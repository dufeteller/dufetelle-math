# Development and research modules

The supported imports are listed in the [import guide](IMPORTS.md).
`Foundations` is independent of the model proofs. The G0 application
retains its existing modules, theorem names and import paths.

The Heston development is organized by mathematical role.

| Area | Contents |
| --- | --- |
| [Approximation](../LSV/Heston/Approximation/CalibratedLaws.lean) | Cutoff coefficients and initial laws, selected approximations and common scalar marginal |
| [CIR](../LSV/Heston/CIR/UniformMoments.lean) | Generator, Laplace estimates, moment evolution and regularization defect |
| [Estimates](../LSV/Heston/Estimates/EntropyEnergy.lean) | Conditional moments, entropy, compactness and derivative estimates |
| [Limits](../LSV/Heston/Limits/CommonOccupation.lean) | Tightness, occupation measures, convergence of fluxes and logarithmic regularity |
| [Model](../LSV/Heston/Model/WeakSolution.lean) | Physical coefficients, stochastic reconstruction, calibration and Sobolev transport |

The verified helpers retain their original declaration names. Historical
`LSV.Heston.Steps.*` and `LSV.Heston.Preparation.*` modules forward to their
current locations. The public Heston statements are in
[MainTheorems](../LSV/MainTheorems/HestonCalibratedWeakExistence.lean). Their proof
uses the common positive-factor construction through
[PositiveFactorSpecialization](../LSV/Heston/Model/PositiveFactorSpecialization.lean).
The [factor generator](../LSV/Analysis/PhysicalFactorGenerator.lean) is shared
by the CIR and general generator comparisons.
The [constant horizon carrier](../LSV/Heston/Experimental/ConstantHorizon.lean)
is an optional experimental module outside the Heston theorem's import
closure. Work on uniqueness and strong existence for the coupled equation
remains separate from the verified weak-existence statements.

The positive-factor development uses the same theorem entry-point convention.
[MainTheorems](../LSV/MainTheorems/PositiveFactorCalibratedWeakExistence.lean)
constructs the witness. [Model/WeakSolution](../LSV/PositiveFactor/Model/WeakSolution.lean)
defines the solution and exposes the stochastic equations with their original
coefficients. The [proof route](POSITIVE_FACTOR_FORMAL_SCOPE.md#proof-structure)
locates the approximation, entropy and limit modules.

The build and audit tools are in [scripts](../scripts) and
[verification](../verification/README.md). Historical reference data is in
[verification/audit](../verification/audit/README.md). Generated Lean output and
verification receipts go to the ignored `.lake/` and `verification/local/`.
The [documentation project](../docbuild/README.md) is built separately.
