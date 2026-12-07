# Stochastic differential equations

The reusable entry
`DufetelleMath.StochasticDifferentialEquations.LinearAdditive` treats
additive scalar equations with linear drift. The separate scalar target
diffusion entry `LSV.Scalar.TargetDiffusion` contains the exact weak and
strong stochastic equations used in calibrated applications.

For a specified law, first pin the measure and Brownian input pair. Then
decide whether the theorem must compare trajectories with shared inputs,
construct a realization of one law, or compare entire path distributions
on different weak bases. The positive CIR comparison has a positivity
hypothesis for both paths and takes the ordinary local Itô certificates.

[Examples with a scalar law and an LSV application](../../Examples/ConstantCoefficients.lean) ·
[Realization and uniqueness](../Recipes/Realization.md)
