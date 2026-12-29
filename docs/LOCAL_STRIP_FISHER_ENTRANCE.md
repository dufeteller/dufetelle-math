# Local strip Fisher energy and a centered moment just above one

Replace the three spatial inputs of the
[conditional clock](CONDITIONAL_FISHER_CLOCK.md) by the following.
The joint point, bounded elliptic SDE and coefficient assumptions
are unchanged. Put $R=(1+(x-x_0)^2/t)^{1/2}$.

* The scalar price law has positive mass on intervals and is locally
doubling: $q_t([x-h,x+h])\le C q_t([x-h/2,x+h/2])$ for
$0<h\le c\sqrt t/R$.
* For almost every time, on every interval of length $2\sqrt t$,
the reference conditional density satisfies
$$
 \sqrt t\int_{x-\sqrt t}^{x+\sqrt t}\int_{\mathbb R}
 (|\partial_l\sqrt{\pi(t,l,y)}|^2+
  |\partial_y\sqrt{\pi(t,l,y)}|^2)\,dy\,dl\le C .
$$
This is unweighted in price, with weak derivatives. Assume a
Lebesgue version of the normalized conditional density.
* For some $1<k\le2$, uniformly almost everywhere,
$\pi(|y-m(t,x)|^k)\le Ct^{k/2}$, where $m=\pi(y)$.

Then the nonlinear path laws agree. The integral is uniform over
price windows and times; a global Fisher integral weighted by $q$
has not been substituted for it.

## 1. Traces in scaled coordinates

In a unit scaled price window around $x$, set
$G(u,z)=t^{1/4}\sqrt{\pi(t,x+\sqrt t u,y_*+\sqrt t z)}$ for
any factor translation $y_*$. Its $H^1((-1,1)\times\mathbb R)$
norm is uniformly bounded by normalization and the assumed integral.
In particular the $L^2_z$ distance between two slices is at most
$C|u-v|^{1/2}$ by the fundamental theorem in Hilbert space. The
same estimate holds in $L^1$ for their squared densities. Also
the trace at zero is uniformly bounded in $H^{1/2}(\mathbb R)$:
multiply by a fixed cutoff in $u$ equal to one near zero and
Fourier transform in both variables. Cauchy–Schwarz in the dual
price frequency $\xi$ uses
$\int(1+\xi^2+\eta^2)^{-1}d\xi=\pi/\sqrt{1+\eta^2}$.
The resulting trace bound is independent of the translation.
One-dimensional Sobolev embedding gives every finite $L^p$ norm
for the square root with $p\ge2$, and hence every finite $L^p$
norm for the scaled density with $p\ge1$.

At prices separated by at most a sufficiently small multiple of
$\sqrt t$, the density distance is less than $1/2$. The centered
moment puts at least $7/8$ of each distribution within $C_k\sqrt t$
of its mean. These intervals must intersect, so the means differ
by at most $2C_k\sqrt t$. Chaining and averaging over the price
law as in the parent proof gives $|m-y_0|\le C\sqrt t R$.
The estimates initially hold at regular prices; the continuous
$L^1$ version extends them by local boundedness of the means and
uniform integrability of first moments, since $k>1$.

For any $1<p<k$ the centered scaled densities $f$ are relatively
compact in $H_p=L^2((1+z^2)^{p/2}dz)$. Local compactness follows
from Rellich for the square roots on bounded intervals in $L^4$.
For the tail choose $p/k<\theta<1$. Hölder gives
$$
 \int_{|z|>M}|z|^p f^2
 \le M^{p-k\theta}
 (\int |z|^k f)^\theta
 (\int f^{(2-\theta)/(1-\theta)})^{1-\theta}.
$$
This tends uniformly to zero. Translating to the initial factor
center yields the first polynomial moment estimate of the two-weight
argument with weight exponent $p$ instead of four and growth $R^p$.

## 2. Modified clock and moving floor

Choose $0<\alpha'<\min(\alpha,(p-1)/2)$, where $\alpha$ is the
original Hölder exponent of $V$. Boundedness gives this weaker global
modulus. In Section 2 of the parent argument the bump derivative
ratios use only doubling, since the bump is positive on the middle
half and the support is the full interval. The spatial variation
of the normalized test over radius $\delta\sqrt t/R$ is now
$O((\delta/R)^{1/2})$. The covariance contribution is
$O(t^{\alpha'/2})$ by the centered moment. Thus the quotient rule
gives, for the same fixed smooth tests,
$$
 |B'(u)|\le C_{\delta,T}(R^{3/2}+t^{\alpha'/2}R^2)/t
 \quad(t/2\le u\le t).
$$
The denominator is positive on each compact interval by the price
support and continuity of bump expectations (also by the time-change
argument). The endpoint approximation errors are $O(\sqrt\delta)$.
Consequently the clock is now $L=R^{3/2}+t^{\alpha'/2}R^2$.
The weak modulus upgrades to $H_p$ continuity in base coordinates
by the same compactness argument: the centered moment of order $k$
already bounds the scaled shifts once a common interval carries
positive mass.

Use the averaged floor proportional to $(1+z^2)^{-p/2}$ in
Section 3 of the parent proof. This is integrable since $p>1$,
and the $H_p$ error controls the chi-square approximation.
After compact factor convolution, the scaled profile and its
kernel derivatives decay as $O((1+|z|)^{-k})$ by the centered
moment and bounded shifts. This is dominated by the floor. All
relative derivative estimates follow with the new clock.
For any $\sigma>0$,
$R^{3/2}\le C t^{-\sigma}+C t^{\sigma/3}R^2$ by Young.
Thus the critical coefficient has vanishing logarithmic average.

## 3. Match the entrance exponents

In the [two-weight proof](TWO_WEIGHT_EXACT_ENTRANCE.md) take
$w_0=(1+(y-y_0)^2/t^{2\beta})^{p/2}$ with
$1/(2+4\alpha')<\beta<1/2$. The squared dual weight integral
of $|y-y_0|^{\alpha'}$ scales as $t^{\beta(1+2\alpha')}$
because $p>1+2\alpha'$. For $t\le1$ the new conditional bound is
$\int w_0\pi^2\le C t^{-1/2}R^p$. On $R\le 3t^{-\kappa}$
the squared flux error is therefore bounded by
$C t^{\beta(1+2\alpha')-1/2-p\kappa}$.
Choose $\kappa>0$ small enough for a positive exponent and
$\kappa<1/2$. The weighted tail and cutoff argument uses only
polynomial growth and the same logarithmic derivative bounds.
It gives the exponential entrance estimate. Choose $0<\sigma<2\kappa$
above and apply [critical closure](CRITICAL_WEIGHT_RESETS.md),
followed by the frozen cylinder restart.

This reduces the moment order and weakens the spatial Fisher
and price comparison requirements. It does not derive the new
assumptions from (H), (L), (C) or cover unbounded contrast.
No Lean verification is claimed.
