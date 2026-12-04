# Heston–LSV

## Model

The positive factor $Y$ follows the CIR equation
$$
dY_t=\kappa(\theta-Y_t)\,dt+\xi\sqrt{Y_t}\,dB_t.
$$
The log-price $X$ uses effective variance
$A(t,x,y)=a(t,x)y/M(t,x)$, where $M(t,X_t)$ represents
$\mathbb E[Y_t\mid X_t]$. Its drift is $-A/2$ and the Brownian drivers
have constant correlation $\rho$.

| Initial condition | Declaration |
| --- | --- |
| Joint initial law with the moments below | [`heston_calibrated_weak_existence`](../LSV/MainTheorems/HestonCalibratedWeakExistence.lean#L16) |
| Deterministic initial point with $Y_0>0$ | [`heston_calibrated_weak_existence_point`](../LSV/MainTheorems/HestonCalibratedWeakExistence.lean#L35) |

Both declarations are available from `LSV.MainTheorems.HestonCalibratedWeakExistence`.

## Hypotheses

The horizon is finite and positive. The local variance $a(t,x)$ is Borel and
bounded above and away from zero. It has bounded first and second weak
derivatives in $x$ and a spatially continuous representative for almost every
$t$. Time dependence may be Borel.
[Coefficient assumptions in Lean](../LSV/Heston/Approximation/Coefficients.lean)

For the CIR factor, the parameters `kappa`, `theta`, and `xi` are positive and
the constant correlation satisfies $|\rho|<1$. With
$\nu=2\kappa\theta/\xi^2$, the strict Feller condition is $\nu>1$.
The general initial law is supported on positive factor values. It satisfies
$\mathbb E[e^{X_0}]<\infty$, $\mathbb E[Y_0^m]<\infty$ for each positive
integer $m$, and $\mathbb E[Y_0^{-p}]<\infty$ for every $0<p<\nu$. The two
initial coordinates may be dependent. For a point initial law, these
moments follow from $Y_0>0$.
[Inverse-moment requirements for individual proof steps](#estimates-for-the-approximating-laws)

## Conclusions

Lean constructs a continuous path law satisfying the stochastic equations
with the effective variance above. The compensated Brownian product
$W_tB_t-\rho t$ is a martingale. At every time the log-price marginal equals that of the
scalar local-volatility diffusion, and $e^{X_t}$ is a true martingale.
[Stochastic equations in Lean](../LSV/Heston/Model/WeakSolution.lean)

The occupation density in physical coordinates has both weak spatial
derivatives integrable on each positive-time window. Its $1/r$ root and
its weak spatial derivatives belong to $L^r$ there for
$1<r<2\nu/(1+\nu)$, with integrals taken over all of $\mathbb R^2$.
[Regularity in Lean](../LSV/Heston/Model/SobolevRegularity.lean)

The theorem concerns weak existence and the stated regularity. Uniqueness
and strong existence for the coupled Heston–LSV equation remain open in
this development. [Compiled examples](../Examples/Heston.lean) check the
regularity range at $\nu=3/2$ and for $\nu>1$ arbitrarily close to one.

## Proof structure

1. [CIR coefficients](../LSV/Heston/Model/PositiveFactorCoefficients.lean)
   verify (P1)–(P4) with $g_*=1$ and the original Feller ratio. Integer
   factor moments give all positive real moments by domination.
2. The [common positive-factor theorem](../LSV/MainTheorems/PositiveFactorCalibratedWeakExistence.lean)
   constructs the law and the occupation density using integrability of
   $e^{X_0}$ and the factor moments. The [positive-factor proof guide](POSITIVE_FACTOR_FORMAL_SCOPE.md#proof-structure)
   describes the approximation and limit steps.
3. The [Heston specialization](../LSV/Heston/Model/PositiveFactorSpecialization.lean)
   presents that same physical law and density through the Heston solution
   interface. The regularity classes agree at $g_*=1$.

## Estimates for the approximating laws

The comparison below concerns initial **inverse** moments. The model and
the other initial-law hypotheses of each declaration are linked in the
first column.

| Lean result | Initial inverse moments | Conclusion |
| --- | --- | --- |
| [Calibrated weak existence](../LSV/MainTheorems/HestonCalibratedWeakExistence.lean#L16) | Every order $0<p<\nu$ | Solution with the calibrated marginal and physical Sobolev regularity |
| [Path tightness](../LSV/Heston/Limits/PathTightness.lean#L598) | One order $\alpha>0$, which can be arbitrarily small | Tightness and a subsequence of continuous path laws with the prescribed initial trace |
| [Positive-time smoothing](../LSV/Heston/CIR/InverseMomentSmoothing.lean#L52) | None | Uniform inverse moments of order $0<p<\nu$ on every interval separated from zero |
| [Integrated moment bound](../LSV/Heston/CIR/InverseMomentOccupation.lean#L36) | A bound in terms of the clipped initial moment of order $p-1$ | Inverse moment of order $1<p<\nu$ integrated over the whole horizon |
| [Log coefficient defects](../LSV/Heston/CIR/DefectWithoutInitialInverse.lean#L117) | None | Time-integrated absolute drift and variance errors tend to zero in logarithmic coordinates |

The smoothing estimate for the selected cutoff laws is
$$
\mathbb E[(Y_t^n)^{-p}]
\le C\,\mathbb E[(t+Y_0^n)^{-p}],
\qquad 0<p<\nu,\quad 0<t\le T.
$$
The selected periodic laws inherit the positive-time bounds.
[Periodic transfer](../LSV/Heston/Estimates/PeriodicMoments.lean)

For path tightness, occupation bounds at a power strictly above one
control the factor generator and the calibrated price coefficient.
The price estimate conditions jointly on time and log-price.
[Factor generator budgets](../LSV/Heston/Estimates/ConditionalBudgets.lean) ·
[Price occupation budgets](../LSV/Heston/Estimates/OccupationPriceBudget.lean)
