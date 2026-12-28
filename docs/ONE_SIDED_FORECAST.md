# One-sided spatial increments and an averaged scalar transition test

Use the hypotheses and notation of [scalar forecasts](SCALAR_FORECAST.md)
except for its two increment tests. Keep the full target (H).
The following replacements still imply equality of the one-time
and trajectory laws. At each $x\ge a_*>0$ put $R=1+x$,
$\ell=t/R$ and $u=t+\tau\ell^2$. Require on both rays:

1. Uniformly for $t\le v\le t+\ell^2$, $x/2\le z\le z'\le z+\ell$,
   $n(v,z')-n(v,z)\le o(1)/R$. There is no absolute value.
2. For each fixed $0<\tau\le1$ and each fixed smooth nonnegative
   nonzero bump $H$ supported in $[-1,1]$, take the increasing
   payoff $W$ of scalar forecasts with curvature $H/\ell$.
   Write $P=P_{t,u}$, $q_t$ for the scalar price law and
   $F(z)=P n(u,\cdot)(z)-n(t,z)$. Require uniformly in $x$
   $$
   \frac{\int (PW)F\,dq_t}{\int PW\,dq_t}\le o(1)/R^2 .
   $$
   This is a signed average. It suffices to test a countable
   family of bumps equal to one on $[-2b,2b]$ and supported
   on $[-3b,3b]$ for $b=2^{-j}$, $j\ge2$, and a sequence
   $\tau\downarrow0$ for each such bump.

One can restrict the second test to good score dates. On those
dates the original pointwise test implies it, since starts below
$x/2$ contribute exponentially little and $\int PW\,dq_t$
is bounded below by $c_b\ell^2 q(t,x)$ for sufficiently small
fixed $\tau$ by local mass and the displacement estimate.
The first test allows steep outward decreases. It has not been
shown to imply the second.

## Two flanking averages

Suppose good dates admit peaks of fixed height $d$ as $t\to0$.
Put $c=n(t,x)$ and $q_0=q(t,x)$. The local score estimate in
[peak width](PEAK_WIDTH.md), applied also to $n$, yields
$$
 \sup_{|z-x|\le 8b\ell}|n(t,z)-c|\le C b
$$
for fixed small $b$ and sufficiently small $t$. Indeed the
mean square bound on the derivative applies on each half interval
since its length exceeds $t^2/R$. The constant is independent
of $b$. The same holds for $D$, and the price density is comparable
to $q_0$ there. Take $b$ small enough that $D\ge d/2$ throughout.

In scaled coordinates use the central bump specified above and
two nonnegative smooth bumps supported on $[-6b,-4b]$ and
$[4b,6b]$, each a rescaling of a fixed profile of positive
integral. Their initial masses are comparable to $b\ell q_0$.
For each bump the expectations against $1,V,V^2$ change by at
most $C_b\tau\ell q_0$ during the step by the localized Itô
estimate of scalar forecasts. Thus the left and right weighted
mean values $l,r$ differ from $c$ by at most $Cb+C_b'\tau$
once $\tau$ is small enough relative to $b$. The constants
multiplying $b$ here and below are independent of $b$.

For any price in the central support, the one-sided test applied
from the left and towards the right gives
$$
 r-o(1)/R\le n(v,z)\le l+o(1)/R
$$
by integration against the corresponding normalized bumps.
Take $9b<1$. This traps the central mean on both sides at every
intermediate date, even though decreases are unrestricted.
The central second moment about $c$ starts at least
$c_1 d b\ell q_0$ and loses at most $C_b\tau\ell q_0$.
Subtract the squared offset of the mean and use ellipticity
as in scalar forecasts. For sufficiently small $b$, then
sufficiently small fixed $\tau$, and finally small $t$,
$$
 E_v[Ha(D+n-c)]\ge c_2 d b\ell q_0
$$
with $c_2>0$ independent of $b,\tau$. Consequently the joint
increment is at least $c_3 d b\tau\ell^2 q_0$, since the drift
and covariation errors are $O_b(t\tau\ell^2 q_0)$.

## Scalar endpoint bound

In the two-copy covariance calculation order the endpoints.
The payoff difference is nonnegative, so only the upper bound
on the ordered mean difference is needed. The covariance thus
has the same upper bound $o(\ell^2 q_0)$ as before. The middle
term is at most $o(\ell^2 q_0)$ by the signed test and
$\int PW\,dq_t\le C_b t^2 q_0$.

For the last term the old two-sided modulus cannot be used.
Instead $PW-W\ge0$ and its integral is at most
$C b\tau\ell^2 q_0$ by the scalar generator and central bump
mass estimate. On $|z-x|\le8b\ell$ multiply this by $Cb$.
Outside this interval, reaching the central bump requires
displacement at least $5b\ell$. The strip argument of scalar
forecasts, with the Gaussian exponent divided by $\tau$, bounds
the outside contribution by
$C\tau\ell^2 q_0\exp(-c_4 b^2/\tau)+o(\ell^2q_0)$.
Indeed the first two strips have mass $O(\ell q_0)$ and the
others sum by $\sum_{j\ge2}\exp(Cj-c j^2/\tau)$, with the far
region beyond $x/2$ handled by the starting density lower bound.
Use boundedness of the mean here.

Choose $b$ so the $O(b^2)$ coefficient is smaller than
$c_3 d b/4$, then $\tau$ so the exponential error is smaller
than the same quantity and all preceding persistence bounds hold.
The remaining little-oh terms vanish for fixed choices. This
contradicts the joint lower bound. The good-date conclusion,
dyadic averaging and path comparison follow as in scalar forecasts.

Lean checks the ordered covariance, flanking bounds, variance
subtraction and averaged error arithmetic. The stochastic estimates
and identification of the laws remain analytical. In particular
this does not derive the reference assumptions from (H), (L), (C).

[A two-date linear excess ratio](EXCESS_SECANT.md) recovers the variance test without a spatial increment assumption on the mean.
