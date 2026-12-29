# Local score control only on high-variance sections

Use [the entropy barrier](ENTROPY_WINDOW_BARRIER.md) with ordinary
uniform first Wasserstein Lipschitz continuity of reference factor
sections. Keep the full target (H), bounded elliptic joint point
setting, ordering, strip, trace and global exponential reference
score assumptions. Delete the numerical production threshold.

Write $r$ for the reference density, $R$ for its factor section,
$v=\operatorname{Var}_R V$ and
$$
 J=1+\eta^{-1}\log R\exp(\eta t|\nabla\log r|^2)
$$
with fixed $\eta>0$ small enough for the retained global moment.
On each ray let $C(t,l)$ be the scalar linear excess at displacement
$l$ and $A_h=\log C(t,l-h)-\log C(t,l+h)$.
Assume for some $0\le p<5/3$, every $d>0$ and all sufficiently
small fixed $h>0$ that at small times
$$
 l\ge2,\quad v(t,x_l)>d\quad\Longrightarrow\quad
 J(t,x_l)\le B_{d,h}(1+t^{-p}+t A_h^2). \tag{1}
$$
Then the one-time joint laws and the trajectory laws agree.
No smallness is required of $B_{d,h}$. This is an extra reference
test. It is not asserted that the marginal determines joint scores.

## 1. Simultaneous exceedances

Fix $d,\epsilon>0$ and finite $M>0$. By spatial Lipschitz continuity
of $v$ choose $h<1/8$ so $v>d/2$ on the interval of radius $2h$
about a point with $v>d$. Write $B=1+|B_{d,h}|$. If at such a point
with $2\le l\le t^{-M}$ one has
$$
 J>2B(1+t^{-p})+\epsilon l^2/t,
$$
then $A_h\ge c_{d,h,\epsilon}l/t$ by (1). This bounds below the
integral of $g=-\partial_l\log C$ on the middle half of the interval.
For $k=a q/(2C)$ the spatial cutoff calculation of
[excess level flux](EXCESS_LEVEL_FLUX.md) and Hölder therefore give
$$
 \int_{l-2h}^{l+2h}g k v\,dw\ge c_{d,h,\epsilon} l^3/t^3-C_{d,h},
$$
where the integrand is evaluated at displacement $w$.
For $l\in[L,2L]$, $s\le t\le2s$, this consumes at least
$cL^3/s^3$ of the integral on the enlarged shell at small times.
The slab budget there is at most $CL^3/s$ under ordinary transport.
Thus the fraction of dates with such a simultaneous exceedance
is $O_{d,h,\epsilon}(s)$ on each shell. Summing to $s^{-M}$
costs $O_{d,h,\epsilon,M}(s(1+|\log s|))$ on both rays.

On $|x-x_0|\le2$ the fraction of dates with variance supremum
above $d$ tends to zero by [conditional selection](CHART_FREE_CONDITIONAL_SELECTION.md)
and uniform spatial Lipschitz continuity of $v$. Thus except on
a set $\mathcal B$ of vanishing slab fraction, inside the polynomial
window either $v\le d$ or $J\le 2B(1+t^{-p})+\epsilon l^2/t$.
Use essential exceedances and spatial almost-everywhere statements.

## 2. Entropy transfer

If a difference exists, write $E$ for entropy, $y=1+\log(1/E)$.
The entropy barrier and [polynomial localization](POLYNOMIAL_PRICE_WINDOWS.md)
give $c t^{-5/3}\le y\le C t^{-P}$ near zero for some finite $P$.
Take $2M+1>P$. Let $F$ be conditional relative entropy, $H$
conditional Hellinger distance and $D(v)=1+\log(D_0^2/v)$ for a
fixed positive upper bound $D_0$ on multiplier oscillation, with
infinite value at zero. By the pointwise algebra in
[reference variance discount](REFERENCE_VARIANCE_DISCOUNT.md)
and signed production,
$$
 tE'\le CE+C\int q\min(FJ/D(v),H^2J).
$$
This uses no additional exponential discount test. The retained
global moment gives $\int q e^{\eta J}\le e^{L(t)}$ with $L\ge1$
of bounded dyadic averages. Since $H^2\le2$ and $\int qH^2\le E$,
Jensen and the scalar Gaussian tail give
$$
 \int qH^2 J\le CE(y+L),\qquad \int qH^2 l^2/t\le CE y .
$$
Indeed normalize by $e=\int qH^2$ when positive and use monotonicity
of $e\log(C/e)$ for small $e$. Outside the polynomial window the
second entry of the minimum costs at most $CE(1+L)$ by Jensen
on that set, the Gaussian tail and the upper bound on $y$.

On $v\le d$ split at $J=K(y+L)$ with sufficiently large fixed $K$.
Below the split the cost is at most $K E(y+L)/D(d)$ by the first
entry of the minimum. Above it the second costs at most $CE$ by
the exponential moment. On good dates the remaining interior
sections cost at most $2B E(1+t^{-p})+C\epsilon E y$. On exceptional
dates use the unrestricted $CE(y+L)$ bound. Thus
$$
 -t y'\le C(1+L)+
 C(D(d)^{-1}+\epsilon+1_{\mathcal B})y+CB(1+t^{-p}).
$$
The structural constant multiplying $y$ is independent of
$d,h,\epsilon$. Divide by $y$. The contributions of $(1+L)/y$
and $(1+t^{-p})/y$ are integrable against $dt/t$ by the barrier
and $p<5/3$. The exceptional indicator has zero logarithmic average
by dyadic summation. Integrating backwards gives
$$
 \limsup_{t\downarrow0}\frac{\log y(t)}{\log(1/t)}
 \le C(D(d)^{-1}+\epsilon).
$$
Letting $d,\epsilon$ decrease contradicts the lower exponent $5/3$.
Thus joint laws coincide at each date, and the retained strip
uniqueness and continuity argument gives equality on path space.

Neither (1) nor the other joint assumptions have been deduced from
(H), (L), (C). The argument is analytical without Lean verification.

[Conditional score in probability](CONDITIONAL_SCORE_IN_PROBABILITY.md) gives a separate criterion after removing the marginal score.
