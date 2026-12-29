# Conditional selection without a joint chart

## Statement

Take the full price target (H), a joint point start on the plane,
bounded factor volatility and factor drift of at most linear growth.
Use the calibrated weak equation, with price variance $aV/m$,
$m=P[V]$ and $P=P(t,x,dy)$ the conditional factor section.
Assume $V$ positive, locally uniformly bounded above and away from
zero and uniformly spatially Lipschitz on compact boxes, with
$V\le C_J\exp(C_J y^2)$ locally in price. No chart or separate
local mean bound is assumed.

Suppose $V(t,x,y)=\Phi(t,x,F(x,y))$ with $F$ continuous and
$\Phi$ nondecreasing in its last argument. For every compact price
interval $J$ and $0<\delta<1$,
$$
 \int_\delta^1\int_J \operatorname{Var}_{P(Ts,x)}(V(Ts,x,\cdot))
 \,dx\,ds\longrightarrow0. \tag{1}
$$
This includes time-independent spatial profiles with several peaks.
The balance below also applies without the ordering assumption,
including at the critical frequency $1/t$.

## 1. Scalar score convergence

Extract from any sequence $T\downarrow0$ the weak time limit
$\bar a(s,x)$ of $a_T=a(Ts,x)$ locally uniformly in the spatial
test point as in [common tangent charts](COMMON_TANGENT_CHART.md).
Only the scalar part is used. Write $I(s,x)$ for the minimum scalar
action from $x_0$ with variance $\bar a$, and $q$ for the price
density. On compact interior boxes in positive rescaled time,
$$
 L_T=T\log q(Ts,x)\to -I,\qquad
 \partial_x L_T\to p=-I_x\quad\text{strongly in }L^2. \tag{2}
$$
For the first assertion the scalar endpoint bounds give the
logarithmic asymptotic for balls. For precision, split off the last
$\lambda T$ of time. The Gaussian upper kernel bound on the ball
of radius $r$ costs only a polynomial prefactor and outside it
costs $\exp(-c r^2/(\lambda T))$ times that prefactor. Take
$\lambda\downarrow0$ then $r\downarrow0$. For the lower bound
use radius $\lambda$ and the Gaussian lower kernel on that ball,
losing at most $C\lambda$ in rate. Continuity of the scalar cost
and local Gaussian bounds give pointwise and local $L^2$ convergence.
The scalar control argument in
[averaged factor comparison](AVERAGED_FACTOR_COMPARISON.md)
gives local Lipschitz continuity, $-2I_s=\bar a I_x^2$ and
$I_x\ne0$ almost everywhere off the start.

For the derivative, the logarithmic estimate in
[full target comparison](FULL_TARGET_BRANCH_TRACE.md) gives local
$L^2$ boundedness. The scalar equation yields in distributions
$$
 2\partial_s L_T=T\partial_x(a_T L_{T,x}+T c_T)
           +a_T L_{T,x}^2+T c_T L_{T,x},\qquad
 c_T=\partial_x a_T+a_T .
$$
This follows by the same positive-slab convolution and chain rule.
Thus $a_T L_{T,x}^2$ converges against smooth compact tests to
$\bar a p^2$. Also $a_T(L_{T,x}-p)$ tends weakly to zero in
local $L^2$: integrate by parts in price against smooth tests and
use $L_T+I\to0$ and the uniform spatial Lipschitz bound.
Expanding the weighted squared error with a smooth cutoff proves
(2) by ellipticity.

## 2. A smoothed conditional equation

Fix $B$ smooth compactly supported in price and factor.
Put $b=P[B]$, $c=P[BV]/m$, evaluated at $(Ts,x)$ below.
Both are uniformly bounded. For a smooth compact test $\phi(s,x)$
inside the box and a smooth periodic function $H$, set
$r=1/(Ts)$. Then
$$
 \int \phi\left\{s^{-2}H'(r)b
       -\tfrac12 H(r)a_T p^2(c-b)\right\}\,ds\,dx\to0. \tag{3}
$$
Here no time regularity of the multiplier is needed.

Use $K(v)=C\exp(-\sqrt{1+v^2})$ of unit integral and
$K_h(z)=K(z/h)/h$, now at a **fixed** small ratio $h=\alpha T$.
Set $Q=K_h*q$, $f_h=K_h*(qb)/Q$ with convolution in price at
physical time. The weak equation and quotient rule give
$$
 T^2\partial_t f_h=
 \frac{T^2}{2Q}\{K_h''*(qa c)-f_h K_h''*(qa)\}+O_\alpha(T).
$$
All lower order terms use $|K_h'|\le C K_h/h$, conditional
mean price variance $a$, conditional Cauchy-Schwarz for the mixed
coefficient and bounded coefficients on the derivative support of
$B$. This is an identity of absolutely continuous time sections
with a uniformly bounded scaled derivative. Testing at $t=Ts$
and integrating by parts gives the left derivative contribution
$\int\phi s^{-2}H'(r)f_h+O(T)$.

We detail the passage in the quotient, since $b,c$ can oscillate
on the convolution scale. With $z=x-hv$, the normalized density
$$
 D_T(s,x,v)=K(v)q(Ts,x-hv)/Q(Ts,x)
$$
converges in integrated $L^1(ds\,dx\,dv)$ on the test box to
$$
 D(s,x,v)=K(v)e^{-\alpha v p(s,x)}/
                \int K(w)e^{-\alpha w p(s,x)}dw .
$$
Indeed on bounded $v$ the log ratio to $q(Ts,x)$ converges to
$-\alpha v p$ by (2), spatial translation continuity and integration
along the segment. To control exponentiation, enlarge the price
interval with a fixed margin. The spatial maximal function of
$1_{\rm enlarged}|L_{T,x}-p|$ tends to zero in $L^2$ there.
Off a set of vanishing measure it is at most one. For segments
in the enlarged interval the absolute log ratio there is bounded
by $\alpha |v|(\|p\|_\infty+2)$. Choose $\alpha$ small so this
is at most $|v|/2$. For segments leaving the interval the integrated
unnormalized tail relative to $q(Ts,x)$ is bounded by
$C h^{-1}\exp(C/T-\mathrm{margin}/h)$ using the scalar lower
bound and unit mass. Decrease $\alpha$ once more. This proves
convergence in measure of the normalizers and integrated convergence
of the normalized kernels on the good set by truncation. On its
complement both normalized kernels have mass one.

The same replacement works with the bounded factor $K''/K$.
For the denominator derivative this yields strong local $L^1$
convergence of $T^2 K_h''*(qa)/Q-a_T p^2$ to zero, since
$a_T$ is spatially Lipschitz and
$\int (K''/K)D\,dv=\alpha^2 p^2$ by two integrations by parts.
For the numerator tested in space-time, move the shift $hv$
from $c$ onto the limiting kernel and the test by change of
variable. This costs $o(1)$ by spatial $L^1$ translation continuity
for each fixed $v$, then exponential domination. The factors
$H,H'$ depend only on time and $a_T$ is uniformly Lipschitz.
The same reasoning replaces $f_h$ by $b$ in tested integrals,
including with weight $p^2$ by boundedness and translation
continuity. These steps prove (3) without strong convergence of
the conditional sections.

## 3. Ordered multipliers

Set $H=1$ and approximate $B=\arctan F$ on the tested prices by
smooth compact tests, truncating first in factor. This is legitimate
also for $c$: on any fixed large box $|y|\le M$ the multiplier has a
uniform positive lower bound. On sections with at least half the
mass there, $m$ is bounded below. The remaining sections have
vanishing integrated measure by the conditional Gaussian tail estimate
in full target comparison. On the good sections the tilted tail
is bounded by the ordinary conditional exponential square tail times
a fixed constant. The same estimates give bounded integrated moments
of $P[V^k]$ for any fixed finite $k$ at small times.

Now $c-b$ is nonnegative, being
$$
 \frac{1}{2m}\int\!\!\int
 (\arctan F(y)-\arctan F(y'))(V(y)-V(y'))\,dP(y)dP(y')
$$
with common price and time suppressed. Equation (3), ellipticity
and $p^2>0$ almost everywhere force $c-b\to0$ in local integrated
absolute value. This follows by discarding $\{|p|<\epsilon\}$
then sending $\epsilon$ to zero, since $c-b$ is bounded.
Cauchy-Schwarz and the integrated second moment of $m$ give
vanishing integrated covariance.

For clarity, continuity of $F$ alone need not give a uniform inverse
modulus across prices. At each fixed price on $[-M,M]$, however,
the supremum of $|V(t,x,y)-V(t,x,y')|$ over all dates and pairs
with $|\arctan F(x,y)-\arctan F(x,y')|\le\epsilon$ tends to zero.
Otherwise compactness gives a limiting equal-level pair, on which
all profiles agree, contradicting uniform spatial Lipschitz continuity.
A measurable bound is obtained by the common Lipschitz constant
times the maximum distance of such pairs to the compact equal-level
set at that price (measurable by compact-valued Borel selection).
Use dominated convergence for these close pairs. On the other pairs
the squared multiplier difference is bounded by a fixed multiple
of the covariance integrand divided by $\epsilon$. Conditional
tails remove the factor box. This proves (1) on interior slabs,
then up to the endpoints by uniform integrability, and on the full
sequence by extraction.

The estimate concerns dispersion within each law. Distinct laws
could concentrate at different levels. Neither equality of their
means nor positive-time uniqueness follows here. This is an
analytical proof without Lean verification.

[Common local factor slope](COMMON_LOCAL_FACTOR_SLOPE.md) compares different laws near the price start without ordering.
