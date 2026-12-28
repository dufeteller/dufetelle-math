# Counting by tail probabilities instead of pointwise density ratios

## Conditional theorem

In case 2 of [ray duration](RAY_DURATION.md) the stronger
tail-to-density condition can be replaced by the following estimate
for the scalar calibrated price on each outward ray:
$$
 Q_t(x+kt/(1+x))\le Q_t(x)/2,\qquad x\ge a_*>0. \tag{1}
$$
The constant may depend on $a_*$. In particular the conclusion
holds for (H) targets with the extra spatial bound
$$
 |\partial_x a(t,x)|\le C/(1+|x-x_0|)\quad\text{a.e.} \tag{2}
$$
There is no time regularity requirement. For example
$a(t,x)=2+\eta(t)\sin(\log(1+(x-x_0)^2))$ for measurable
$|\eta|\le1$ meets the price requirements without requiring a
separable target. This checks only the price hypotheses.

Keep the reference mean gradient bound $|n_x|\le C_{a_*}t^{-\gamma}$
with $0\le\gamma<1/2$, the bounded smooth multiplier, finite
matched starting levels, score and strip conditions of ray duration.
There is no time modulus or gradient assumption on the second
conditional moment. We neither prove (1) under unrestricted (H)
nor infer the other hypotheses from the price condition.

## Why the drop follows from (2)

Work in one outward coordinate. It suffices to treat $x\ge1$:
on $a_*\le x\le1$ use [the fixed-distance drop](PRICE_TAIL_H.md).
Fix $0<\delta<1/4$ to be chosen. Stop at $(1-\delta)x$ and
write $\tau\le t$ for the remaining duration. The case $\tau=0$
contributes nothing. Extend the drift and volatility below $x/2$
by their values at $x/2$. The new coefficients are globally
$C/x$-Lipschitz by (2) and ellipticity. Couple starting at the
stopping level using the same Brownian increments. The probability
of disagreement by the terminal time is bounded by
$$
 \epsilon\le C\exp(-c x^2/\tau)
$$
by the maximal exponential martingale bound, since the displacement
needed to hit $x/2$ is at least $x/4$. The constants here do not
depend on $\delta$. For the extended equation the probability $p$
of terminal displacement at least $\delta x$ satisfies
$p\ge c_0\exp(-C_0\delta^2 x^2/\tau)$ uniformly for sufficiently
small times depending on $\delta$. Indeed in the time-changed
Brownian representation require the position at the earliest
clock time $c_1\tau$ to lie in $[\delta x+2\sqrt\tau,
\delta x+3\sqrt\tau]$ and subsequent increments up to $C_1\tau$
to stay above $-\sqrt\tau$. Choose $\delta$ so that
$C_0\delta^2<c/2$, then take time small enough that $8\epsilon\le p$.

For the extended process the derivative-flow argument in
[the price tail proof](PRICE_TAIL_H.md) gives, with a cutoff rising
from zero to one over displacement $[\delta x,\delta x+k\tau/x]$,
$$
 \tfrac{\delta x}{2}\,q_1
 \le (C_K x/k)p+(Cx/k)\exp(-c' K^2 x^2/\tau),
$$
where $q_1$ is the probability of exceeding the far end of that
interval. To see the scaling, the cutoff derivative is at most
$2x/(k\tau)$, the stochastic integral of the volatility derivative
has quadratic variation at most $C\tau/x^2$, and the derivative
flow on the event of maximum at most $K$ costs $C_K\tau$.
The expectation on the complement costs at most
$C\tau\exp(-c'K^2x^2/\tau)$ by Cauchy-Schwarz as before.
Smooth spatial approximations preserve these constants, and the
limit uses terminal atomlessness. First choose $K$ large enough
to dominate the lower bound exponent for $p$, then $k$ so that
$4q_1\le p$.

For the original conditional transition the two probabilities are
at least $p-\epsilon$ at the near end and at most $q_1+\epsilon$
at the far end. Since $8\epsilon\le p$ the latter is at most half
the former. Replacing $\tau$ by $t$ in the far offset only reduces
its probability. Integrate over hitting times, and use
$2/(1+x)\ge1/x$ for $x\ge1$ to get (1) with a changed constant.

## Uniform peak detection without a density ratio

Write $\ell=t/(1+x)$, $h=k\ell$. Iterating (1) gives
$Q_t(z+h)\le Q_t(z)/2$ for every $z\ge x$.
At a good time of the reference score test, the log-density
comparison of ray duration gives $q(t,z)\le C_k q(t,x)$ for
$x\le z\le x+h$ by subdivision at scale $\ell$. Thus
$$
 Q_t(x)\le 2\int_x^{x+h}q(t,z)dz\le C\ell q(t,x).
$$
This is needed only at the peak **start**. Combined with the
geometric tail drop it gives the initial weighted exponential
moment of the smooth excess test of ray duration. The subsequent
localization uses bounded displacement moments, not a density
ratio at later times. The rise of size $c_d$ is therefore still
detected within $C\ell^2$.

## Count the rises with squared instead of linear excess

On $s\le t\le3s$ and $z\in[R,2R]$, put $C_z=E[(X-z)_+^2]$,
$P_z=E[a\,1_{X>z}]$ and $k_z=P_z/C_z$. Here $X$ is outward price.
Use $N_z=E[(X-z)_+^2 V]/C_z$. The geometric bound gives
$E[(X-z)_+]\le C(s/R) Q_t(z)$ and $C_z\le C(s/R)^2Q_t(z)$.
Moreover under each of the normalized tail and squared excess
measures the expected overshoot is $O(s/R)$. For the squared
excess, bound the part below $h$ directly by $h$. Above $h$,
bound the third moment by $h^3 Q_t(z+h)\sum_{j\ge1}(j+1)^3
2^{1-j}$ and use $C_z\ge h^2 Q_t(z+h)$, taking $h=kt/(1+z)$.
Bounded reweighting by the target does not change this order.

Hence $|N_z-n(t,z)|\le Cs^{1-\gamma}/R$. By
[the squared excess equations](EXCESS_CLOCK.md),
$$
 N_z'=k_z\left(\frac{E[a\,1_{X>z}(n+D)]}{P_z}-N_z+O(s/R)\right)
       \ge -C k_z s^{1-\gamma}/R .
$$
Only $D\ge0$ is needed here. Since
$(\log C_z)'=k_z(1+O(s/R))$, the Brownian lower bound on $C_z(s)$
yields $\int_s^{3s}k_z\le C R^2/s$. Boundedness of $N_z$ then
gives total variation at most $C(1+R s^{-\gamma})$.
The same moving net and Fubini count of ray duration applies:
the fraction of good peak times on each annulus is bounded by
$C_d s^{1-2\gamma}$. The logarithmic number of annuli and the
common exceptional score times are harmless. The finite price
moment criterion gives equality of one-time and then trajectory
laws, conditionally on the other hypotheses.

Lean checks scalar estimates in the coupling, clock and counting
arguments. The stochastic estimates remain analytical.
