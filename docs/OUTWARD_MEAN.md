# An outward test of the mean equation without a growth threshold

## Statement

Use the bounded smooth-multiplier hypotheses of
[reciprocal tail](RECIPROCAL_TAIL.md) and (H). Assume in addition
that the reference conditional mean $n$ has locally continuous
spatial derivatives through order two and is locally absolutely
continuous in time, with these derivatives and its time derivative
bounded by a polynomial in price uniformly on each positive time
strip (almost everywhere for the time derivative). This extra
regularity is used in the product rule and at infinity.

On either ray write $x=e(X-x_0)$ with $e=\pm1$ and use outward
derivatives. Fix any $a_*>0$. For $x\ge a_*$ assume
$$
 n_x\le L(t),\qquad 2n_t+a n_{xx}\le K(t)
$$
with nonnegative measurable envelopes allowed to depend on $a_*$.
Then for small times
$$
 \operatorname*{ess\,sup}_{x\ge a_*}D(t,x)
 \le C_{a_*}\big[t(1+L(t))+t^2K(t)\big],\qquad
 D=\operatorname{Var}(V\mid X)/n .
$$
For comparison retain the remaining assumptions of
[averaged variance](AVERAGED_VARIANCE.md), including positive-strip
regularity, matched finite initial levels and the reference score
condition. It suffices that the right side truncated at one tend
to zero in logarithmic average near zero on both rays for each
$a_*$. Then the laws agree at each date and on path space. There
is no restriction on the unrestricted entropy growth exponent $A$,
no variance width hypothesis and no extra condition on the target.
The derivative conditions are additional assumptions on the solution.

## Exact identity and sign

For a fixed level $z\ge a_*$ let $\phi=0$ on $x\le z$ and
$\phi=(\exp(e(x-z))-1)/e$ above it. Then
$\phi''-e\phi'=\delta_z$ in distributions and $\phi'=1+e\phi$
above the threshold. In outward notation the equations are
$$
 2q_t=(aq)_{xx}+e(aq)_x,\qquad
 2(qn)_t=(aq(n+D))_{xx}+e(aq(n+D))_x-2(qG)_x+qf,
$$
where $G$ is the conditional covariation rate of outward price
and multiplier and $f$ twice its conditional drift. Both are bounded.

Test the second equation by $\phi$ and the first by $n\phi$.
The time terms differ by $2\int q\phi n_t$. Specifically the
second equation gives $aq(n+D)(z)+\int q(2G\phi'+f\phi)$,
whereas the first gives $aqn(z)$ plus
$\int aq[(2\phi'-e\phi)n_x+\phi n_{xx}]$.
Subtracting and solving for the variance gives
$$
 (aqD)(z)=\int_z^\infty q\left[
 \phi(2n_t+a n_{xx})+a(1+\phi')n_x-2G\phi'-f\phi
 \right]dx .
$$
All fields are at the same time. In particular the spatial
curvature has a **plus** sign. The calculation is justified first
on positive time strips with smooth time tests. Truncate in price
and smooth the kink by spatial convolution, so the delta term
converges at Lebesgue points. The time product rule follows by
mollifying the mean on compact sets, with the derivative bounds
giving dominated convergence. Cutoff terms vanish by polynomial
growth and Gaussian price tails from bounded characteristics.
Fubini gives the identity for almost every time and threshold.

## Tail estimate

Write $Q(z)=\int_z^\infty q$ and $B=\int_z^\infty q\phi$.
By [the original Mills estimate](LINEAR_EXCESS.md) and Tonelli,
$$
 B=\int_z^\infty Q\phi'\le Ct\int_z^\infty q\phi'
 \le Ct(Q(z)+B).
$$
Hence $B\le 2Ct Q(z)$ and $\int q\phi'\le 2Q(z)$ for small
times. Positivity of both derivative weights in the exact identity
gives $(aqD)(z)\le C Q(z)[1+L+tK]$. Apply Mills again at $z$
and use ellipticity. Boundedness of $D$ and $n$ then gives the
annular variance condition of averaged variance after truncation.
The central estimate and path identification are unchanged.

## A sufficient curvature condition

On the enlarged ray $x\ge a_*/2$ assume only the upper bounds
$n_t\le U(t)$ and $n_{xx}\le J(t)$ in addition to the stated
regularity, with $U,J\ge0$. At an inward distance
$h=\min(a_*/2,(1+J)^{-1/2})$, Taylor's upper bound gives
$$
 n(x-h)\le n(x)-h n_x(x)+Jh^2/2 .
$$
Thus $L=C_{a_*}(1+\sqrt J)$ works by boundedness of the mean,
and $K=2U+\|a\|_\infty J$. In particular $t^2(U+J)\to0$
suffices. Large negative derivatives require no corresponding
small-time lower bounds. This criterion does not derive such
envelopes from the primitive assumptions or handle unbounded
multipliers.

Lean checks scalar product expansion, the signs of the one-sided
bounds, overshoot absorption and the inward tangent estimate.
The weak testing and comparison arguments remain analytical.

[The moving interval criterion](FIRST_ORDER_WINDOWS.md) replaces the curvature assumption with local first derivative integrals.
