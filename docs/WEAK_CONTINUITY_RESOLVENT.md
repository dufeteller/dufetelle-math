# Fixed-resolution uniqueness from weak continuity and a fractional moment

Use the joint point model of [fixed factor resolvent](FIXED_FACTOR_RESOLVENT.md)
with the same coefficient bounds and autonomous factor. **Remove
local boundedness of the scalar price density.** The target may
be any bounded measurable uniformly positive function of time and
price. Below we first justify this deletion for the original metric
test, then give a sufficient criterion on just one reference law
without a prescribed metric.

## 1. Exponential tilts give the missing strip integrability

Under either law and for fixed real $\theta$ put
$$
 Z_t^\theta=\exp\left(\theta\int_0^t s\,dB
 -\tfrac12\theta^2\int_0^t s^2du\right).
$$
Boundedness makes this a true martingale. Since $b,s$ are bounded,
$e^{\theta(Y_t-y_0)}\le C_{\theta,T} Z_t^\theta$.
Under the measure with density $Z_T^\theta$, the price has the
same bounded elliptic quadratic variation rate $v$ and bounded
drift $-v/2+\theta\rho s\sqrt v$. Its time-price measure has
a square integrable density $q^\theta$.

For completeness the [scalar smoothing proof](ONE_SIDED_TUBE_ENTRANCE.md)
does not require drift proportional to variance for this assertion.
With smoothed density $u$, variance flux $v_0$ and drift flux $b_0$,
one has $c u\le v_0\le C u$, $|b_0|\le C_\theta u$.
For the right tail $P$ of $u-g$ with fixed smooth compact
probability $g$, differentiation gives
$$
 (\|P\|_2^2)'=-\int (u-g)v_0+2\int P b_0
 \le -c'\|u\|_2^2+C_\theta(\|g\|_2^2+\|P\|_2^2).
$$
The initial tail norm is bounded independently of mollification.
Integrate and use weak compactness. This also covers $\theta=0$.

Consequently $q\int e^{\theta(y-y_0)}d\pi_i\le C q^\theta$
almost everywhere, where the tilted density is specific to law $i$.
On every compact price region the parent kernel estimate gives
$$
 \|S(q\pi_i)\|_w^2
 \le C q^2\int e^{|y-y_0|/e}d\pi_i
 \le C q(q^{1/e}+q^{-1/e}).
$$
The superscripts denote tilt parameters, not powers. The last
product is integrable by Cauchy–Schwarz. The same argument applies
to bounded coefficient multiples and to the first kernel derivative.
This supplies precisely the local input in Section 3 of the parent
proof. No change to the nonlinear equation under the original
measure is made.

## 2. A probability-level criterion

Write $R_x=\sqrt{1+(x-x_0)^2}$. Let $\sigma:[0,T]\to[0,S_0]$
be an increasing continuous bijection, locally Lipschitz for
positive dates, absolutely continuous on the closed interval.
Examples include $\sigma(t)=t^\gamma$ for any $\gamma>0$.
Use a version of $\pi$ defined for all price points and positive
dates. Suppose there is a measurable center $m(t,x)$ such that

* $\sup_{t,x}\int |y-m(t,x)|^\beta d\pi_{t,x}<\infty$
  for some $\beta>1/2$;
* the bounded-Lipschitz distance between $\pi_{t,x}$ and
  $\pi_{s,l}$ tends uniformly to zero as
  $R_x|x-l|+R_x^2|\sigma(t)-\sigma(s)|\to0$.

The center need not be differentiable. The second condition uses
the original factor coordinate. The two path laws then agree.
In particular the condition does not require a density of the
conditional factor law, a small moment, or an exponential coupling.

First, at sufficiently small fixed distance in this test the
centers differ by a bounded constant. Indeed a fixed radius
contains at least $7/8$ of each probability around its own
center. A one-Lipschitz cutoff of the first ball enlarged by one
shows that the two enlarged balls intersect. By chaining first
in clock time at $x_0$, then in price with mesh comparable to
$1/R_x$ along the segment to $x$, this gives
$|m(t,x)-y_0|\le C(1+|x-x_0|^2)$.
The uniform modulus extends the probability version to clock
zero at each price by completeness of the bounded-Lipschitz
metric on probabilities on the line (or tightness and uniqueness
of the weak limit). Use a limiting center there, or simply
ignore the endpoint in the averages below.

## 3. Construct a density with the required logarithmic derivatives

Fix the small resolvent length $e$ first. Choose $1<p<2\beta$,
then choose $D\ge pe$ and normalize
$F(z)=c_D(1+z^2/D^2)^{-p/2}$. Thus $|F'|\le F/e$.
Write $g_{s,l}=S\pi_{s,l}$ and let $\chi$ be a Lipschitz cutoff
equal to one on $[-1,1]$, zero outside $[-2,2]$, between zero and
one. At each source point put $m'=m(s,l)$ and
$$
 \nu_{s,l}=\chi((y-m')/A)\pi_{s,l}
 +\left(1-\int\chi((y-m')/A)d\pi_{s,l}\right)\delta_{m'},
 \qquad
 b_{s,l}=(1-\epsilon)S\nu_{s,l}+\epsilon F(y-m').
$$
The truncation parameter $A$ is large and the mixture fraction
$\epsilon$ is small. Each $b$ has factor log slope at most $1/e$.
For fixed $A,\epsilon$ and all nearby source points,
$$
 c_\epsilon F(y-m(t,x))\le b_{s,l}(y)
 \le C_{A,\epsilon,e} F(y-m(t,x)).
 \tag{2}
$$
This uses only the bounded displacement of centers and the bounded
support relative to $m'$ before the exponential convolution.

Average $b_{s,l}$ with a nonnegative smooth product bump in
$(\sigma(s),l)$ centered at $(\sigma(t),x)$ with radii
$\delta/R_x^2,\delta/R_x$, normalized on the actual clock interval.
Use Lebesgue measure in clock coordinates. Take $\delta$ small
relative to $S_0$ and the center-comparison distance. A bump
positive near zero has uniformly positive retained mass after
rescaling. Call the averaged probability density $r$. From (2),
differentiating only the kernels and normalization gives
$$
 |\partial_x\log r|\le C R_x,\qquad
 |\partial_t\log r|\le C R_x^2|\sigma'(t)|,\qquad
 |\partial_y\log r|\le1/e .
$$
Indeed the integrated absolute derivatives of the normalized
kernels cost $O(R_x)$ and $O(R_x^2)$ in price and clock units,
including differentiation of their radii. The polynomial center
growth gives the required upper bound on $1/r$. Thus the derivative
test has $G=C(1+|\sigma'|)$.

## 4. Uniform chi-square accuracy

Let $F_m=F(y-m(t,x))$. By Minkowski,
$$
 \|K_e*(\pi_{s,l}-\nu_{s,l})\|_{L^2(1/F_m)}
 \le C\int_{|z-m'|>A}(1+|z-m'|^{p/2})d\pi_{s,l}(z)
 \le C A^{p/2-\beta}.
$$
Here the translated kernel has weighted norm at most
$C(1+|z-m'|^{p/2})$ by the exponential tail. The same argument
uniformly bounds the full smoothed norms. Moreover
$\|g_{t,x}-g_{s,l}\|_{L^2(1/F_m)}\to0$ uniformly as the test
distance goes to zero. On a fixed interval about $m(t,x)$ this
follows because the translates of $K_e$ have uniformly bounded
Lipschitz norms. The weighted tails are uniformly small by
splitting the source at half the interval radius and using the
preceding moment estimate outside and exponential decay inside.

By (2), averaging and the triangle inequality, the square root
of the chi-square error is at most
$$
 C\epsilon^{-1/2}
 \left(o_{\delta\downarrow0}(1)+A^{p/2-\beta}+\epsilon\right).
$$
The lower comparison constant here is proportional to $\epsilon$
independently of $A$. Choose $\epsilon$ small, then $A$ large,
then $\delta$ small. This verifies the parent metric hypothesis.
The smoothed tail energy identifies the joint laws at every date;
the separate fixed-mean cylinder restart identifies path laws.

The uniform weak continuity and centered moment are additional
conditions on one candidate. They have not been derived under
(H), (L), (C). This result retains the joint point, bounded
ellipticity, autonomous factor and bounded factor derivatives.
No Lean verification is claimed.
