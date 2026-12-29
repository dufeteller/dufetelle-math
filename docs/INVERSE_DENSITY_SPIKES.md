# A local inverse-density test at the diffusive price scale

Use [weighted entropy entrance](WEIGHTED_ENTROPY_ENTRANCE.md) and
either of its two trace options as in [joint spikes](JOINT_HELLINGER_SPIKES.md).
The following replaces the spike estimate and its additional joint
score condition. It does not remove the scores defining $W$ itself.

Write $W\le W_0+W_1$ with nonnegative terms. Suppose $W_0$ satisfies
the original averaged exponential test. For almost every $(t,x,y)$
suppose that for every $0<r\le r_0(t)\le1$ one of the two intervals
$I$ of length $r$ with endpoint $x$ satisfies
$$
 p_2(t,x,y)\int_I\frac{du}{p_2(t,u,y)}\le K r. \tag{1}
$$
For a measurable choice $0<r(t)\le r_0(t)$ put
$$
 m(t)=\sup_x\int_{x-r(t)}^{x+r(t)} W_1(t,u)\,du .
$$
It suffices that $m/r$ be integrable in time and $rm$ uniformly
sufficiently small. Then nonlinear path uniqueness holds.

## Weighted interval calculation

Let $h=\sqrt{p_1/p_2}-1$ and $f=p_2h^2$. Freeze time and factor.
For $u\in I$, weighted Cauchy–Schwarz gives
$$
 p_2(x)|h(x)-h(u)|^2\le Kr\int_I p_2|h_x|^2 .
$$
Average $|h(x)|^2\le2|h(u)|^2+2|h(x)-h(u)|^2$ using the probability
density proportional to $p_2(u)$ on $I$. The mass of $I$ is at
least $rp_2(x)/K$ by (1) and Cauchy–Schwarz. Hence
$$
 f(x)\le \frac{2K}{r}\int_{x-r}^{x+r} f+
 2Kr\int_{x-r}^{x+r}p_2|h_x|^2 .
$$
No measurable choice of direction is needed in this last estimate.
Multiply by $W_1(x)$ and integrate in both variables. Tonelli and
$4p_2|h_x|^2=p_1|\partial_x\log(p_1/p_2)|^2$ give
$$
 \int q W_1 d^2\le C(m/r)E+C rm D
$$
where $D=\int q(Z+F)$, by ellipticity, $qd^2\le2\int fdy$
and $\iint f\le E$. Absorb the last term in the parent estimate.
The integrable coefficient of $E$ is handled by the integrating
factor of the joint spike note. For the trace step the $W_0$ cost
is bounded by an integrable function since $d^2\le2$. For closure
apply the parent Osgood argument to $W_0$.

## A density-only check

Suppose each price slice of the reference density at fixed factor
is comparable, with uniform multiplicative constants, to a unimodal
profile increasing up to a mode and decreasing thereafter. Assume
on the interval of radius $2r_0$ about the mode that the profile
is at least a fixed fraction of its maximum. Outside distance $r$
from the mode take the interval toward the mode. Inside use the
central bound. This proves (1), including bounded multiplicative
oscillations of the profile without differentiating them.
For a nondegenerate bivariate Gaussian with covariance $t$ times
a fixed positive matrix, completing the square in price gives this
property with $r_0=c\min(1,\sqrt t)$ for $0<c\le1$. Arbitrary
two-sided Gaussian envelopes with different exponents do not by
themselves give this comparison.

## Moving singularities and the endpoint

With that $r_0$, let
$W_1\le C t^{-\beta}|x-x_*(t)|^{-\gamma}$ for $0<\gamma<1$,
with arbitrary measurable center. Then $m\le C' t^{-\beta}r^{1-\gamma}$.
Choose $r=\eta r_0$ for a sufficiently small constant $\eta>0$.
Near zero the absorption cost is $O(\eta^{2-\gamma}t^{1-\beta-\gamma/2})$
and the entropy coefficient is $O(\eta^{-\gamma}t^{-\beta-\gamma/2})$.
Thus the test allows
$$
 \beta+\gamma/2<1 .
$$
At equality it still works with an extra divisor
$(1+|\log t|)^{1+\delta}$ near zero, $\delta>0$.
For the undamped exact power at equality, any $r\le r_0$ has
$m/r\ge c/t$ near zero by centering the interval at the singularity.
This proves failure of this sufficient integrability test only.
No actual LSV counterexample or general verification of (1) is
asserted. The argument is analytical and has not been checked in Lean.
