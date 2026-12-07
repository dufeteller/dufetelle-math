# Mathematical finance

The log-price diffusion uses local variance $a(t,x)$ times the
variance shape $v(t,x,y)$, divided by its conditional mean
$M(t,x)$ on the same law. In models with a factor-only variance
shape this is the usual conditional moment of $v(t,Y_t)$ given
the log price. The prescribed scalar marginal is the distribution
curve for the one-dimensional local-variance equation.

Choose the actual model contract.

| Factor law | Documentation |
| --- | --- |
| Real-valued with Gaussian initial factor integrability and subquadratic log variance | [Real factor](../../docs/G0_FORMAL_SCOPE.md) |
| Strictly positive with polynomial and inverse-power envelopes | [Positive factor](../../docs/POSITIVE_FACTOR_FORMAL_SCOPE.md) |
| CIR with variance profile $v=y$ and its weaker initial price contract | [Heston](../../docs/HESTON_FORMAL_SCOPE.md) |

Keep the calibrated law, the price marginal and the full joint path
law in view. Fixing M gives a linear stochastic-law comparison even
though it originates from a nonlinear calibrated model.

[Scientific catalogue](../../science/CATALOGUE.md) ·
[Heston example](../../Examples/Heston.lean) ·
[Available uniqueness classes](../LIMITATIONS.md)

[Equations, coefficient bounds and comparison classes](../../docs/CALIBRATED_EQUATIONS.md)
