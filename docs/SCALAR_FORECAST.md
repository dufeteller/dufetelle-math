# A finite-step test using only the scalar price transition

## Statement

Take [averaged variance](AVERAGED_VARIANCE.md) with its variance
test deleted, retaining bounded smooth multiplier assumptions as
in [peak duration](PEAK_DURATION.md), strip regularity, matched
finite initial levels and the reference score bound. Use (H).
On either outward ray let $n$ denote the reference conditional mean.
Use the auxiliary scalar calibrated price with variance $a$ and
outward drift $-ea/2$ for orientation $e=\pm1$. Write $P_{t,u}$
for its transition operator. Its one-time laws are the common
price laws. No Markov property of the original price is required.

For every $a_*>0$, for each $x\ge a_*$ put
$R=1+x$, $\ell=t/R$ and $u=t+\tau\ell^2$ for each fixed $0<\tau\le1$. Suppose uniformly for
small times with $\epsilon(t)\to0$ (allowed to depend on $\tau$) that
$$
 \begin{aligned}
 |n(v,z)-n(v,z')|&\le\epsilon(t)/R
 &&(t\le v\le u,\ z,z'\ge x/2,\ |z-z'|\le\ell),\\
 P_{t,u}n(u,\cdot)(z)-n(t,z)&\le\epsilon(t)/R^2
 &&(z\ge x/2).
 \end{aligned}
$$
Then the original one-time and trajectory laws agree. These tests
only involve increments and scalar transitions over fixed fractions of the
local time scale. They replace the small-time derivative bounds of
[the outward test](OUTWARD_MEAN.md). They are extra conditions,
not consequences established here of (H), (L), (C). The original
positive-strip comparison and fixed-coefficient assumptions remain.

For example, on enlarged rays a spatial modulus bounded by
$C t^{-\gamma}|z-z'|$ with $\gamma<1$ implies the first test.
For smooth means the second follows by scalar Itô from
$2n_t+a(n_{xx}-e n_x)\le o(t^{-2})$ uniformly on enlarged rays:
stop on leaving the enlarged ray, using boundedness and the
Gaussian displacement bound to pay for exit. Neither derivative
condition is used below.

## Localization at the beginning of a step

Suppose $h(t)\le1/t$ in the reference score notation and
$D(t,x)>d>0$, where $D=\operatorname{Var}(V\mid X)/n$.
Put $q_0=q(t,x)$ and $c=n(t,x)$. Constants may depend on $a_*,d$.
By [peak width](PEAK_WIDTH.md) the starting density is comparable
to $q_0$ and $D\ge d/2$ on $[x,x+c_d\ell]$, with $c_d\le1$.
By [ray duration](RAY_DURATION.md) the density within distance
$x/2$ is bounded above by $Cq_0\exp(C|z-x|/\ell)$ and
$q_0\ge c_0\exp(-C R^2/t)$ by the reference lower bound.

For both processes the supremum displacement divided by $\ell$
over the step has conditional tails bounded by $C\exp(-c_1 b^2)$
at level $b$, by bounded characteristics. Consequently initial
states in the $j$th strip of width $\ell$ on either side of $x$
contribute at most
$C\ell q_0\exp(Cj-c_2j^2)$ to the probability of reaching
$[x-K\ell,x+K\ell]$ for any fixed $K$, up to distance $x/2$.
The bound also holds with any fixed polynomial in scaled
displacement inside the expectation, changing constants. Beyond
$x/2$ use total mass one and $\exp(-c x^2/\ell^2)$, negligible
even compared with $\ell^m q_0$ for each fixed $m$.
In particular the mass in each such window at any step date
is $O_K(\ell q_0)$.

Fix a smooth bump $0\le H\le1$ supported in $[-3,3]$,
equal to one on $[-2,2]$, evaluated at $(X-x)/\ell$.
For any of $1,V,V^2$ multiplied by this bump, Itô and the local
mass bound give changes in expectation at most $C\tau\ell q_0$.
Constants here are independent of $\tau\le1$. Initially the bump
mass is at least $c'\ell q_0$, the centered first moment is
$O(\epsilon(t)\ell q_0)$ by chaining the spatial increment test,
and the second moment about $c$ is at least $c'_d\ell q_0$.
Hence for sufficiently small fixed $\tau$ the mass and second
moment retain half these lower bounds. The spatial increment
test at each intermediate date then gives
$|n(v,z)-c|\le C(\epsilon(t)+\tau)$ throughout the bump.
Consequently
$$
 E_v[H a(D+n-c)]\ge c''_d\ell q_0 .
$$
Indeed subtract the squared mean offset from the centered second
moment to obtain the integrated conditional variance, then use
ellipticity and boundedness. Choose $\tau$ small depending on
$d$ before sending $t$ to zero.

## Harmonic test and two evaluations of the increment

Use the nonnegative test
$$
 W(z)=\int_{-\infty}^z
 \frac{\exp(e(z-y))-1}{e}\,H((y-x)/\ell)\,\frac{dy}{\ell}.
$$
Thus $W''-eW'=H/\ell$, with the bump now in price units.
Both $W$ and $W'$ vanish below $x-3\ell$ and above it are bounded
respectively by $C b e^b$ and $C e^b$, $b=(z-x+3\ell)_+$.
The original [Mills estimate](LINEAR_EXCESS.md) gives
$Q_t(x-3\ell)\le Ct q_0$ and exponential overshoot tails there
on scale $t$. Integrating these bounds, and using the displacement
estimate for the step, gives
$E_v W\le Ct^2 q_0$ and $E_v|W'|\le Ct q_0$.
For starting points below the support use the summable strip
bounds above, which still hold with an exponential of physical
displacement by the Gaussian tail. All tests are justified by
localization and the same exponential moments.

Let $\Delta$ be the change in $E[W(V-c)]$. The original joint
equation and the preceding lower bound give
$$
 2\Delta=\int_t^u E_v[a H(D+n-c)/\ell+2G W'+fW]\,dv
 \ge c_d \tau\ell^2 q_0
$$
for small $t$, where $G,f$ are the bounded covariation and twice
drift of the multiplier as in the outward test.

At the endpoints the same quantity is the change in
$E[W(n-c)]$ under the auxiliary scalar law. Conditional on
starting at $z$ it splits as
$$
 \operatorname{Cov}_z(W_u,n(u,X_u))+
 (P W)(z)(P n(u,\cdot)(z)-n(t,z))+
 (P W-W)(z)(n(t,z)-c)
$$
with $P=P_{t,u}$. The middle term integrated over starts is at
most $C\epsilon(t)t^2 q_0/R^2$ plus negligible tails from below
$x/2$. For the last term the scalar generator gives
$P W-W=E_z\int_t^u aH/(2\ell)\,dv$. The strip bounds and
$|n(t,z)-c|\le C(1+j)\epsilon(t)/R$ on nearby strips give
an integrated absolute bound $C\epsilon(t)\ell^2 q_0/R$
plus negligible tails.

For the covariance take two independent scalar endpoints from
the same $z$. Its absolute value is bounded by half the expected
absolute product of differences. Write $B$ for the sum of their
scaled absolute displacements. When both endpoints are above
$x/2$ the mean difference is at most $(1+B)\epsilon(t)/R$.
The test difference is at most
$C\ell B\exp((z-x+3\ell)_++\ell B)$ and vanishes unless at least
one endpoint reaches the support. Integrating above $x-3\ell$
uses the initial exponential overshoot bound, below it the strip
sum. If an endpoint is below $x/2$ and the product is nonzero
the two endpoints are separated by at least $x/2-3\ell$, giving
a negligible term by Gaussian displacement and Cauchy-Schwarz
with the unconditional exponential price moment. The integrated
covariance therefore costs at most
$C\epsilon(t)\ell t q_0/R+o(\ell^2 q_0)$.

Since $\ell=t/R$, all three upper costs sum to $o(\ell^2 q_0)$
for fixed $\tau$. This contradicts the lower bound. Thus on good
dates the supremum of $D$ tends to zero on each ray. The bad
score dates have vanishing slab fraction. Boundedness gives the
logarithmic variance criterion, followed by the same one-time
and path identification as in averaged variance.

Lean verifies the endpoint splitting, one-sided transfer, scale
identity and scalar contradiction. The stochastic estimates and
comparison remain analytical.

[Two flanking averages](ONE_SIDED_FORECAST.md) allow one-sided spatial control and signed averages of the forecast error.
