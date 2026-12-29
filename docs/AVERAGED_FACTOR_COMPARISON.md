# Conditional factor comparison under oscillating coefficients

## Result

Use [common tangent charts](COMMON_TANGENT_CHART.md), including
its local mean and chart assumptions. Take bounded factor volatility
and drift of at most linear growth. No time convergence, logarithmic
modulus or bounded variation is required of $V$.
Assume $V$ is uniformly strictly increasing in the factor on compact
sets: for each compact price and factor box and each $d>0$, the
infimum of $V(t,x,y')-V(t,x,y)$ over that box with $y'-y\ge d$
is positive uniformly at small times. The decreasing case works
with the sign reversed.

For conditional factor laws $P_1,P_2$ of the two solutions, every
compact price interval $J$, $0<\delta<1$ and $1\le p<\infty$,
$$
 \lim_{T\downarrow0}\int_\delta^1\int_J
 W_p(P_1(Ts,x),P_2(Ts,x))^p\,dx\,ds=0 . \tag{1}
$$
Here $W_p$ is Wasserstein distance on the factor line and the price
measure is Lebesgue measure. If also for each compact price set
$V(t,x,y)\le C_J\exp(C_J y^2)$ at small times, then
$$
 \lim_{T\downarrow0}\int_\delta^1\int_J
       |m_1(Ts,x)-m_2(Ts,x)|^p\,dx\,ds=0 . \tag{2}
$$
The growth condition is used to integrate the multiplier in the
tails, not to compare the factor laws. These are averages on
shrinking time intervals, not a result at every terminal date.

## 1. Two directions at a regular space-time point

Extract from any sequence $T\downarrow0$ the common chart $Z$,
scalar variance $\bar a$ and joint covariance $\bar C$ of common
tangent charts. The scalar minimum action $I(s,x)$ at horizon $s$
equals the joint minimum action at horizontal coordinate $Z(x)$
with factor endpoint free. These equalities hold simultaneously
for $0<s\le1$ since weak-star time convergence tests every
subinterval. The action bounds are in the $T\log$ convention.

On compact subintervals of positive horizons and bounded price
sets $I$ is jointly Lipschitz. The budget argument of
[last-interval comparison](TERMINAL_CONTROL_SPLICE.md) gives
uniform spatial bounds there, using a constant control increment
of size $\Delta R/\sqrt s$. The cost cannot increase with time
by waiting at the endpoint. Cutting off the last $h$ of a scalar
minimizer with last cost $E_h$ shows
$$
 I(s-h,x)-I(s,x)\le C\sqrt{h E_h}-E_h\le C' h .
$$
Indeed the penultimate point differs by at most $C\sqrt{h E_h}$
and the earlier cost is at most $I(s,x)-E_h$. This also controls
the opposite time increment by shifting the horizon.

At almost every $(s,x)$ with $x\ne x_0$, take the derivatives
$I_s,p=I_x\ne0$, $z'=Z'(x)>0$ and time Lebesgue values of the
tangent coefficients. The time values may be taken simultaneously
at every spatial point, by taking a countable dense set and using
the uniform spatial Lipschitz bounds on compact sets.
The joint free-endpoint value $J_0(s,z)=I(s,Z^{-1}(z))$
is differentiable at $(s,Z(x))$ with derivatives $I_s,p/z'$.

For any optimal terminal factor $y$, append to the path over
$[s,s+h]$ the deterministic velocity
$C_i(v,Z(x),y)(p/z',0)^\top$ in chart coordinates, with
$C_i(v,z,y)=\bar C(v,Z^{-1}(z),y)$. The action of this segment
equals
$\tfrac12(p/z')^2\int_s^{s+h}\bar C_{11}(v,x,y)\,dv+o(h)$
by spatial continuity. Expanding the endpoint value at the
**original** point and using optimality gives
$$
 I_s+\tfrac12(p/z')^2\bar C_{11}(s,x,y)\le0 .
$$
Conversely truncate the optimal joint path at $s-h$. Its final
cost $E_h$ is $O(h)$ by the Lipschitz value bound and
$E_h\le C(h+\sqrt{hE_h})$. Expanding the earlier value at the
same point gives, for the removed horizontal displacement $\Delta z$,
$$
 E_h\le h I_s+(p/z')\Delta z+o(h).
$$
Young's inequality on the actual joint control bounds
$(p/z')\Delta z$ by $E_h+\tfrac12 h(p/z')^2\bar C_{11}(s,x,y)+o(h)$.
Here the whole last path segment stays within $O(h)$ of its endpoint
by the cost bound. This proves the reverse inequality. The identical
one-dimensional argument gives $I_s+p^2\bar a(s,x)/2=0$.
Consequently **every** optimal terminal factor satisfies
$$
 \bar C_{11}(s,x,y)=\bar a(s,x) Z'(x)^2 . \tag{3}
$$

The entry $\bar C_{11}$ is the time weak-star limit of $aV$.
Uniform strict monotonicity survives this limit by the lower bound
on $a$ and spatial continuity. Thus there is a unique optimal
factor endpoint $Y_*(s,x)$ almost everywhere, common to both laws.
On compact price and horizon sets it is bounded by the uniform
control budget and bounded factor volatility. It has a measurable
version by inversion of the monotone function in (3).

## 2. Passing from optimal endpoints to conditional laws

Fix a horizon $s$ for which the preceding assertions hold for
almost every price. At each such $x$, excluding a fixed neighborhood
of $Y_*(s,x)$ raises the terminal cost strictly, even when the
price varies over a sufficiently small neighborhood of $x$.
This follows by compactness of bounded-budget paths and uniqueness
of the endpoint. The path upper bound of common tangent charts
then gives an upper probability exponent strictly below $-I(s,x)$
for this event. The scalar density lower estimate of last-interval
comparison applies at horizon $s$ by truncating a scalar minimizer
at $s-\theta$ and using the Gaussian kernel on the last $\theta T$.
Dividing by that bound gives an exponentially small integral in
Lebesgue price of the conditional probability of the excluded
factor values. Use Lebesgue points of $Y_*(s,\cdot)$ and a finite
disjoint Vitali selection as in
[strong conditional traces](STRONG_CONDITIONAL_TRACE.md).
For every fixed cutoff $M$ this gives
$$
 \int_J P_i(Ts,x)\big[\min(M,|Y-Y_*(s,x)|^p)\big]\,dx\to0 .
$$

Here is a uniform tail estimate to justify removal of the cutoff
and averaging in $s$. Linear growth of the drift and bounded
factor volatility give for $t$ small and $b$ large
$\Pr(|Y_t|>b)\le C e^{-c b^2/t}$. Indeed the integral Grönwall
bound involves the Brownian martingale maximum and
$\int_0^t |X_v|dv$. For the latter apply Jensen to
$\exp(c(\int_0^t |X_v|dv)^2/t)$ using the scalar Gaussian
marginals. The scalar lower bound on $J$ is at least
$c_J t^{-1/2}\exp(-C_J/t)$. Hence
$$
 \int_J P_i(t,x)(|Y|>b)\,dx
 \le C'_J\sqrt t\,\exp((C_J-c b^2)/t).
$$
For large $b$ this controls every polynomial tail uniformly and
also any fixed exponential square weight after shortening the
time horizon. Thus the conditional $p$th moments about $Y_*$
converge to zero in integrated price for almost every $s$, with
an integrable uniform bound. Apply dominated convergence and
the triangle inequality through $\delta_{Y_*}$ to obtain (1)
along the extraction. For (2) compare each mean with the **same**
$V(Ts,x,Y_*(s,x))$. On bounded factor sets use the spatial
Lipschitz bound and outside use the exponential tail just proved.
The integrated absolute differences vanish. Local boundedness
of the means upgrades their difference to all finite powers.
Every initial sequence admits such an extraction, proving both
limits without assuming a unique tangent.

The strict monotonicity and chart assumptions are additional.
Averaged conditional concentration does not imply equality of
the original laws at positive dates. This is an analytical
argument without Lean verification.

[Ordered multiplier traces](ORDERED_MULTIPLIER_TRACE.md) compare nonmonotone profiles with a common temporal ordering.
