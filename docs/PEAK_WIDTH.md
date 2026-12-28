# Width of conditional variance peaks and a fixed power test

[A flat cubic test](FLAT_CUBIC.md) proves the local little-oh estimate with an additional first-moment profile hypothesis.

## Conditional theorem

Use the hypotheses of [finite price moments](WING_MOMENTS.md)
except its variance test. In particular retain the positive-strip
regularity, matching finite initial levels, bounded coefficient and
reference score assumptions. Denote the outward price by $x$ on
either ray, let $R$ be the reference conditional probability,
$n=R(V)$ and $D=R(V^2)/n-n$. Choose the moving cutoff exponent
$m$ as in that theorem. The following **fixed power**, unweighted
by the price density, suffices on each ray for each $a>0$:
$$
 \int_s^{2s}\int_a^{2s^{-m}}(1+x)D(t,x)^2\,dx\,dt=o(s^2).
 \tag{1}
$$
Then the original one-time and path laws agree. This condition
uses no prescribed modulus of the conditional moments. It still
tests very distant prices. The little-oh improvement is substantive.

## Width estimate from the reference alone

Write $S=\partial_x\log r$ for the outward joint reference score
and $h(t)=\log\iint r\exp(\lambda t|\nabla\log r|^2)$ as in
[score lower bound](SCORE_LOWER.md). Call times with $h(t)\le1/t$
good. In $[s,2s]$ the fraction of bad times is $O(s^2)$ by the
dyadic second moment hypothesis. The marginal lower estimate
obtained by integrating the reference lower bound near an initial
site gives, at good times and $x\ge0$,
$$
 q(t,x)\ge c t^{-1/2}\exp(-C(1+x)^2/t).
$$
Differentiation of conditional expectations gives
$\partial_x R(f)=R(f_x)+R((f-Rf)S)$ for $f=V,V^2$.
Hence $|D_x|^2\le C(1+R(S^2))$ by boundedness and positivity.
For $J=[x,x+\rho]$, $t^2/(1+x)\le\rho\le1$, Jensen first
under $R$ and then in normalized Lebesgue measure gives
$$
 \lambda t\fint_J R(S^2)
 \le h(t)+\log(1/\rho)-\log(\inf_J q)
 \le C(1+x)^2/t .
$$
Thus the oscillation from the left endpoint is bounded by
$K\rho(1+x)/t$ by spatial Cauchy-Schwarz, with fixed $K$
increased to dominate $1+\sup V$. This is an averaged derivative
bound, not an assumed Lipschitz estimate.

For height $H=D(t,x)\ge2Kt$ take $\rho=Ht/(2K(1+x))$.
Throughout $J$ the height is at least $H/2$. Consequently
$$
 \int_J (1+y)D(t,y)^2dy\ge H^3t/(8K).
$$
Writing $M_s(t)$ for the spatial integral in (1), every such
interval starting at a point of $[a,t^{-m}]$ fits inside the
enlarged integration range for sufficiently small $s$. Thus at
good times
$$
 \sup_{a\le x\le t^{-m}}D^3\le (2Kt)^3+8K M_s(t)/t .
$$
The slab average of the supremum of $D$ is at most
$C(s+s^2+(s^{-2}\int_s^{2s}M_s)^{1/3})$ by Hölder and boundedness
at bad times. Under (1) it tends to zero. Since $nD$ is the
conditional variance, the moving price moment test follows by
unit mass of $q$ and dyadic summation.

## What the quantitative estimate settles locally

On a fixed positive compact interval enlarged slightly to the
right, [the reciprocal-tail theorem](RECIPROCAL_TAIL.md) gives
$\iint D\le Cs^2$ over the slab. This alone gives only big-oh
for $\iint D^2$. In fact under the score hypotheses vanishing
of the slab average of the spatial supremum on **every** fixed
positive compact interval is equivalent to $\iint D^2=o(s^2)$
on every such interval **if** the time slices of $s^{-1}\int Ddx$
are uniformly integrable under normalized slab time. More precisely,
sufficiency is the cube bound and requires no uniform integrability.
For necessity with that extra assumption, multiply $s^{-1}\int Ddx$
by the bounded spatial supremum tending to zero in slab probability,
and use uniform integrability. This local observation does not
control escape to infinity.

There is another local sufficient test: uniform integrability of
$D/s$ under normalized slab time times Lebesgue measure on the
compact interval. Indeed $D\to0$ in that measure by the reciprocal
tail estimate, so the integral of $(D/s)D$ tends to zero.
Both uniform integrability conditions are additional.

## A sharp scaling obstruction for the estimate alone

Take any smooth nonnegative bump $\phi$ supported in $(-1,1)$
with maximum one and let $D(t,x)=\phi((x-x_*)/t)$ with $x_*>0$.
On a fixed neighborhood of $x_*$ its slab integral and its squared
slab integral are respectively $(3/2)s^2\int\phi$ and
$(3/2)s^2\int\phi^2$ for small $s$. The peak persists at every
time and the spatial derivative is $O(1/t)$, consistent with the
scale of the width bound. This is a scalar test of the estimates,
not a variance constructed from a calibrated diffusion. To close
the general comparison one must still exclude such concentration
using the model, or control its contribution by another argument.
