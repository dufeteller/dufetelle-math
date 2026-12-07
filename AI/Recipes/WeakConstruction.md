# Weak solutions, moments and calibrated quotients

Use this route for existence when only law-level data are prescribed.
Specify the initial joint law first. For positive factors retain the
initial positive and inverse moment bounds at their exact exponents.

1. Approximate the coefficients and solve the regularized equations on
   controlled domains. Obtain direct moment bounds from drift/diffusion
   estimates and inverse moments from the positive boundary estimate.
2. Obtain tightness of time-indexed laws or continuous trajectories from
   moment budgets and their moduli. Extract one common subsequence for
   the density, positive weighted products and the weak derivative fields.
3. Identify the conditional moment fibrewise. Integrability of the density
   and weighted density supplies the exact normalized marginal integral.
   To pass to the limit with a singular quotient, handle null fibres and
   first bound the relevant inverse factors and uniform tails.
4. Identify the original calibrated drift, covariance fluxes and
   martingale problem on the limiting law. Reconstruct Brownian motions
   and identify its scalar marginal.
5. Where a positive-time density version is required, derive it for that
   same scalar law.

Search for `DufetelleMath.MeasureTheory.weighted_products_L1`,
`DufetelleMath.Probability.completed_conditional_moment_calibration`,
`DufetelleMath.Probability.continuous_path_tightness_of_fourth_moment` and
`calibrated_weak_existence`. In positive models distinguish $E[Y^m]$
from $E[Y^{-p}]$ and the threshold $p<\nu$. Passing each weighted
field along an unrelated limit would not give the nonlinear identity.

[Measure tools](../Domains/MeasureTheory.md) ·
[Worked nonconstant local variance](../../Examples/VariableLocalVariance.lean)
