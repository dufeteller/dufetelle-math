# Two growth estimates instead of uniform conditional concentration

[Averaged reference variance](AVERAGED_VARIANCE.md) replaces small global oscillation by a condition away from the starting price.

## Conditional theorem

Use the model and solution assumptions of [score lower bound](SCORE_LOWER.md)
with **no conditional concentration test** and no assumed Gaussian lower
bound. As in [conditional tails](CONDITIONAL_TAIL.md), assume bounded
dyadic averages of $(1+h)^2$ for the reference exponential score,
but impose **no price-dependent cone condition**.

Take $Y_0=y_0$ deterministic. More generally, for the finite initial
support assume
$\max_i|V(t,x_0,y_i)-V(t,x_0,y_1)|\le C\sqrt t$ near zero.
Let $\delta$ bound $\sup_x\operatorname{osc}_y V(t,x,y)$ near zero.
For sufficiently small $\delta$ the original path laws agree.
The smallness threshold may depend on fixed ellipticity, coefficient
bounds and Lipschitz constants, correlation gap, time horizon and
reference score exponent. It does not depend on the comparison
entropy or on its rate of convergence to zero. This is a sufficient
smallness result, not a numerical threshold for particular data.

This includes the multiplier form $V(y)=v_0+\epsilon\tanh y$ for
a single initial site and sufficiently small amplitude at fixed
bounds and score exponent, **provided** the two solutions have the
required regularity and the reference satisfies the score test.
No claim of these properties for that model is made here.
The argument allows any strict correlation bound with smallness
depending on that bound. The original target (H) is unchanged.

## Exponential moments before conditioning

Use $P,R,H,K,E$ of [ordinary entropy](ORTHOGONAL_PRICE.md).
Set $S=\sqrt t\,\nabla\log r$ and
$W=(V(t,x,y)-V(t,x,y_1))/\sqrt t$.
Under either joint law $W$ has a uniform exponential square moment
for a small exponent: Lipschitz continuity bounds its absolute value
by $C(1+(|X-x_0|+|Y-Y_0|)/\sqrt t)$ by inserting the actual initial
label. The displacement bound follows by bounded drift and quadratic
variation rates. This uses no conditional tail bound.

For the score under $p$ use the spatial estimate of
[score lower bound](SCORE_LOWER.md). For small fixed $\eta>0$,
on a slab $s<t<2s$ that proof gives directly
$$
 \iint p(p/r)^\eta\le C e^{C\eta h(t)}(1+P_s(t))^{1/2},
$$
where $P_s$ is the spatial integral of the scaled competitor density
to power $3/2$, of uniformly bounded slab average. Hölder under $r$
with exponents $1+\eta,(1+\eta)/\eta$ now controls
$\iint p e^{b|S|^2}$ for $b\le\lambda\eta/(1+\eta)$.
After another Cauchy-Schwarz choose fixed $b_0>0$ such that
$$
 J=1+\log\int (P+R)e^{b_0(W^2+|S|^2)}dy,\qquad
 L=1+\log\int q e^J dx
$$
satisfy $L\le C(1+h+\log(1+P_s))$. Thus $L^2$ has uniformly
bounded dyadic averages. The exponent $b_0$ uses spatial tail and
score exponents, not the size of the dyadic averages.

## Two bounds with different time behavior

The production inequality in [signed comparison](SIGNED_MIXED.md)
before its final score hypothesis is
$E'\le C\int q H^2 K^2 dx$. The conditional second and fourth
moments of $W,S$ against $P+R$ are bounded by $CJ,CJ^2$,
respectively, by integrating the tail
$\min(2,e^{J-b_0 u})$ for their squares. Centering $W$ by $P(W)$
preserves the bounds up to constants. Thus the original expression
for $K$ gives **both**
$$
 K^2\le C J^2,\qquad K^2\le C(1+\delta^2 J/t).
$$
For the first use conditional Cauchy-Schwarz on the product of
$W-P(W)$ and the price score. For the second use $|V-m|\le\delta$.
All constants can be chosen uniformly for fixed primitive bounds,
without inverse powers of $\delta$.

When $0<E<1$ put $y=1+\log(1/E)$. Since $H^2\le2$ and
$\int qH^2\le E$, for $j=1,2$ one has
$\int qH^2 J^j\le C E(y+L)^j$. Indeed split at $2(y+L)$
and use $u^j\le C_j e^{u/2}$ on the tail with the definition of $L$.
Consequently
$$
 -y'\le C_1(y^2+L^2),\qquad
 -y'\le C_2+C_3\delta^2(y+L)/t .
$$
Here $C_3$ is the coefficient of the linear logarithmic growth
obtained with the second bound. Require $C_3\delta^2<1$.

## Contradiction at zero

On every positive strip the second estimate with the full bounded
oscillation gives Osgood uniqueness from any zero there, since $L$
is locally integrable. If entropy is ever positive, it is therefore
positive at all earlier positive times. Its liminf is zero by the
good-time trace of score lower bound. In fact $E(t)\to0$: the
first inequality gives $ (1/y)'\le C_1(1+L^2)$ while $E<1$.
From trace times tending to zero the integral up to any sufficiently
small fixed time is less than $1/2$ after multiplication by $C_1$.
Thus $1/y$ cannot first reach one, and passing to the sequence limit
gives
$$
 1/y(t)\le C_1\int_0^t(1+L^2)\le C t .
$$
The last inequality sums dyadic averages. Hence $y(t)\ge c/t$.

Choose $C_3\delta^2<\beta<1$. The second estimate yields
$(t^\beta y)'\ge -C_2 t^\beta-\beta t^{\beta-1} L$.
The right side is integrable at zero by dyadic summation.
Integration backwards from a fixed small time gives
$y(t)\le C t^{-\beta}$, contradicting $y(t)\ge c/t$.
Therefore the entropy vanishes identically. Fixed-mean uniqueness
on positive strips and continuity identify the trajectory laws.

The two inequalities together are essential. An estimate of order
$\exp(-c/t)$ on the entropy alone would not imply this conclusion.
This proof does not cover unbounded multipliers, general initial
dispersions or weak solutions lacking the stated regularity.
