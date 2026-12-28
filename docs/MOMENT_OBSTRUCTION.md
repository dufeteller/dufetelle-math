# An obstruction from the price moments

**Correction to the scope of the power-tail and affine comparisons.**
For an autonomous positive factor with full interior path support and
independent noises, the concentration criteria in [power tails](POWER_TAIL.md)
and [one-sided tails](ONE_SIDED_TAIL.md) are impossible for $V=y$.
The uniform tilted mean criterion of [affine tails](AFFINE_TAIL.md) is
also impossible for $V=1+k(t,x)y$ if the slope is uniformly positive
on a time set of positive measure and uniformly bounded above. The
section inequalities remain valid. They give no uniqueness theorem
with nonempty hypotheses in these cases. This is not a counterexample
to uniqueness.

## Necessary random lower bound on the integrated variance

Write $S_t=\exp(X_t-x_0)$ with point initial price and

$$
dS_t=S_t\sqrt{A_t}\,dW_t,\qquad
A_t=a(t,X_t)V(t,X_t,Y_t)/M(t,X_t).
$$

Assume exact one-time calibration to the bounded target of (H) on
$[0,T]$, $T>0$. Suppose there is a sigma field $\mathcal G$ that can be
revealed at time zero while preserving the Brownian property of $W$.
For any nonnegative jointly measurable process $L_t$ known under
$\mathcal G$ with $L_t\le A_t$ almost everywhere, necessarily

$$
\int_0^T L_t\,dt\le a_{\max}T\qquad\text{almost surely}.
$$

Indeed $S$ is a nonnegative local martingale with expectation one at
every time by calibration, hence a true martingale. The stochastic
integral equation continues to hold in the enlarged filtration by
approximation by simple predictable integrands. It remains a true
martingale there by the same expectations. For $u>1$ put
$c=u(u-1)/2$. Calibration and the target exponential martingale give
$\mathbb E S_T^u\le \exp(c a_{\max} T)$. Doob's inequality gives
$\mathbb E\sup_{t\le T}S_t^u<\infty$.

The process $S_t^u\exp(-c\int_0^t L_s\,ds)$ has nonnegative drift
$c(A_t-L_t)$ times itself. Stop to make the martingale part a true
martingale and the drift integrable. The stopped values are dominated
by $\sup S_t^u$, so conditional dominated convergence at time zero gives

$$
\mathbb E[S_T^u\mid\mathcal G]\ge
\exp\left(c\int_0^T L_t\,dt\right).
$$

This step uses no deterministic upper bound on the actual variance.
Taking expectations compares the exponential moments of the integral
with those of the deterministic budget for every $c>0$. A fixed positive
probability of exceeding that budget by any positive amount contradicts
the comparison as $c$ grows. One can also obtain the conditional bound
on a countable sequence of exponents before taking expectations.

[MomentObstruction.lean](../LSV/Calibration/Comparison/MomentObstruction.lean)
checks the measure-theoretic implication from the exponential moment
bounds to an almost sure cap, its specialization to an integrated factor,
and the elementary implication from a tilted tail to a mean bound.
The enlargement, stochastic estimates and support argument are analytical.

## The denominator is essentially unbounded at almost every date

Suppose $Y$ is a strong function of its initial state and its own
Brownian motion $B$, with $(W,B)$ an independent Brownian pair relative
to the original filtration. Reveal the initial state and the whole
$B$ path. Independence of future Brownian pairs from the past and
independence between their components preserve the Brownian property of
$W$. Assume that for every time set $E$ of positive Lebesgue measure
the random variable $\int_E Y_t\,dt$ has unbounded essential supremum.

Take $V=y$ after removing any common positive time and price scale.
If $M(t,x)\le m$ for $q_t$-almost every price on such a set $E$, use
$L_t=1_E(t)a_{\min}Y_t/m$. The budget would give

$$
\int_E Y_t\,dt\le m a_{\max}T/a_{\min}\quad\text{almost surely},
$$

a contradiction. The sets $E_m=\{t:q_t(\{x:M(t,x)>m\})=0\}$ are
measurable by the kernel property. Taking their countable union gives

$$
\operatorname*{ess\,sup}_{x\sim q_t} M(t,x)=\infty
\quad\text{for almost every }t>0.
$$

In fact for every fixed $R>0$ the essential supremum over prices of
the mean-tilted upper mass $H(t,x,R)$ is one at those dates. This follows
from $M(1-H)\le R$. In particular any uniform bound on the weighted
square deviation from a fixed step as in the power-tail criteria would
force $H(R)\le1/2$ for some common large $R$, hence $M\le2R$.
Even a finite date-dependent bound fails almost everywhere.

For the affine multiplier, the tilted mean dominates the raw mean.
A uniform tilted mean bound $B_0$ gives $M\le1+K B_0$ if $k\le K$.
On a time set with $k(t,x)\ge k_0>0$ almost everywhere the preceding
argument applies with $L_t=1_E a_{\min}k_0Y_t/(1+K B_0)$.
More generally it is the product of the multiplier lower envelope and
the reciprocal denominator bound that matters.

## Verifying the support condition

It suffices that every uniform tube of positive radius about a positive
continuous path from a point in the initial support has positive
probability. Indeed choose $\delta>0$ so $E\cap[\delta,T]$ has positive
measure, and take a path rising to an arbitrarily high plateau by
$\delta$. Only tubes staying inside the open state interval are needed.

For example this property holds for the usual CIR coefficients
$dY=(m-kY)dt+\sigma\sqrt Y\,dB$ with $\sigma>0$ and positive start
in the nonattaining regime. Up to exit from a compact subinterval of
$(0,\infty)$ the coordinate $Z=2\sqrt Y/\sigma$ has unit diffusion
and smooth bounded drift on that subinterval. For a prescribed positive
path, enclose its transformed image in the interior of a larger compact
interval. Subtract the time integral of the drift along the prescribed
transformed path and its starting value to obtain a continuous driving
path starting at zero. Brownian motion has positive probability of
remaining uniformly close to this driving path. This follows, for
example, by polygonal approximation, equivalence under a piecewise
linear deterministic shift and positive Brownian small-ball probability.
Gronwall for the stopped integral equation then keeps the solution in
the desired tube, so the stopping time exceeds the horizon. For random
initial data restrict the independent initial state to a sufficiently
small neighborhood of a support point. The same proof works with any
time-independent positive smooth diffusion coefficient and locally
Lipschitz transformed drift on interior compact intervals.

The obstruction has a direct methodological consequence. Bounds on
integrated unconditional moments cannot supply the proposed uniform
conditional concentration for these unbounded models. A comparison
must permit arbitrarily large conditional scales or use a different
quantity.
