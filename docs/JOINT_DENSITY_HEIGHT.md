# A joint density criterion for autonomous multipliers

Use the bounded elliptic setting, (H), mixed trace, scaled density
power, matched labels and strip hypotheses of
[reference variance discount](REFERENCE_VARIANCE_DISCOUNT.md).
No restriction on variation of the multiplier inside a cone is
needed. In particular $V(y)$ may be nonconstant at the starting
factor and may have arbitrary finite contrast. Write $r$ for the
joint reference density, $q$ for its price marginal and $R=r/q$.

Suppose on sufficiently small positive dates that:

* $\log r$ is separately semiconvex in each spatial coordinate,
  with second derivatives bounded below by $-C/t$.
* For every $a_*>0$ and almost all $|x-x_0|\ge a_*$ the
  factor section is log concave, and
  $\operatorname{ess\,inf}_{|x-x_0|\ge a_*}\sup_y R(t,x,y)$
  tends to infinity as $t$ decreases to zero.

All time bounds may use essential versions. Then the original
one-time and trajectory laws agree. In the second assumption the
location of the mode is unrestricted and no rate is required.
For example it suffices there that
$\partial_{yy}\log r\le-k_{a_*}(t)$ with $k_{a_*}(t)\to\infty$.
Indeed integrating the Gaussian upper envelope about a mode gives
$\sup R\ge\sqrt{k_{a_*}/(2\pi)}$.

## Joint curvature supplies a quadratic score envelope

Let $u=|x-x_0|/\sqrt t$ and $G=\nabla\log r$. The supporting
parabola in the price direction, integrated over the factor, gives
$$
 R(e^{h\sqrt t G_x})\le e^{Ch^2/2}
 \frac{q(t,x+h\sqrt t)}{q(t,x)}
 \le C_1\exp(C_2u^2+Ch^2/2).
$$
The last estimate only needs the scalar Gaussian lower bound and
the uniform upper bound $C/\sqrt t$ under (H). In the factor
direction translation gives the same estimate with ratio one.
Integrate in $h$ against a centered normal of variance $4\eta$
with $4\eta C<1$, then use Cauchy-Schwarz for the two components.
Thus $J=1+\eta^{-1}\log R(e^{\eta t|G|^2})\le C'(1+u^2)$.
This uses joint curvature, without an upper bound on the second
price derivative of $\log q$.

## Concentration at any speed

For a log concave probability density with height $M$ at $z$,
its values at $z\pm 2/M$ are at most $M/2$ by normalization
and monotonicity on each side. Concavity of its logarithm then
bounds the density at distance $s\ge2/M$ by
$M\exp(-sM\log(2)/2)$. Integrating inside and outside that radius
gives a second moment about $z$ at most $C/M^2$. Uniform spatial
Lipschitz continuity of $V$ therefore gives
$\operatorname{Var}_R(V)\le C/M^2$ on the two outer rays.

For the center, (3) of
[conditional factor tails](CONDITIONAL_FACTOR_CONE.md) applies
by the polynomial bound just proved, independently of any cone
restriction on $V$. Integrating the minimum of one and that
tail bound, splitting at $h=C(1+u)$ for a sufficiently large
constant, gives $R[d(Y)^2]\le C t(1+u^2)$. Here $d$ is distance
to the nearest initial label. Subtract $V(t,x_0,y_1)$, use the
nearest label, spatial Lipschitz continuity and matching at
$x_0$ to obtain
$$
 \operatorname{Var}_R(V)\le C(t+|x-x_0|^2).
$$
The limsup as time decreases to zero of the global essential
supremum of this variance is at most $C a_*^2$ for every $a_*>0$.
Hence it vanishes.

## Order of the choices

With $v$ the normalized variance and $B=J/(1+\log(1/v))$,
we have $B\le\epsilon(t)(1+u^2)$ with $\epsilon(t)\to0$.
First fix a sufficiently large finite parameter $\lambda$ in
the reference variance criterion. Then shorten the initial time
interval until $\lambda\epsilon(t)$ is below half the Gaussian
price tail exponent. This gives a uniform bound on
$\int q J e^{\lambda B}$ there. The cited comparison and
positive-strip identification conclude the proof.

The height condition alone does not force concentration without
shape control. Conversely the joint lower curvature bounds alone
do not force the heights to grow on the outer rays. Neither
hypothesis is established here for the nonlinear diffusion from
(H), (L), (C). The argument is analytical and not Lean-certified.

[Moving price chart](MOVING_PRICE_CHART.md) avoids the height and factor log concavity hypotheses with a scalar chart and a joint supporting inequality.
