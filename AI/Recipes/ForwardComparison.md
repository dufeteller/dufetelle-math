# Scalar marginal identification and flux coercivity

Use this route for the regular comparison of two periodic calibrated
densities with different conditional moments. Both forward equations
start from the same joint initial density.

1. Test the forward equation with price-only functions. The calibrated
   factor integral reduces the nonlinear flux to the scalar local
   variance times the scalar marginal.
2. Identify the price marginal through uniqueness of the scalar
   distributional forward curve with its initial data. In the periodic
   regular class identify the same derivative and obtain uniform
   positive lower and logarithmic slope bounds.
3. Differentiate the normalized calibrated flux in the weak price
   variable. Subtract the equations and use their common initial trace.
4. At fixed marginal the flux derivative has a multiplication term and
   one rank-one correction. For zero-integral perturbations, estimate the
   correction using $v-1$. The strict coefficient positivity controls
   the principal energy term.
5. Absorb the remainder using the second density's spatial comparison
   budget, close Gronwall and use narrow continuity for every-time
   equality of the one-time laws.

[Flux derivative and regular class](../../LSV/Periodic/CommonMarginal/Uniqueness.lean) ·
[Coercivity](../../DufetelleMath/PartialDifferentialEquations/MarginalFluxCoercivity.lean)
