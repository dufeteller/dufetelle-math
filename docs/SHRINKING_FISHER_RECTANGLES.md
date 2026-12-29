# Shrinking Fisher rectangles and any time loss below one quarter

Keep the hypotheses of [dyadic relative comparison](DYADIC_RELATIVE_FISHER.md)
except for its Fisher condition. For $0\le\delta<1/4$ take
$2\delta<a<1/2$. Write $R=\sqrt{1+(x-x_0)^2/t}$,
$I_\tau=[t-\tau t/R^2,t]$. It suffices for dyadic $0<\tau\le1/4$
to have
$$
 \frac1{|I_\tau|}\int_{I_\tau}\sqrt t
 \int_{|l-x|\le 4\tau^a\sqrt t}\int
 |\nabla_{l,y}\sqrt{\pi(s,l,y)}|^2\,dy\,dl\,ds
 \le C\tau^{-\delta}. \tag{1}
$$
The letter $a$ here is a scale exponent, independent of the price
target. The radii may be capped at a fixed positive multiple of
$\sqrt t$ by decreasing all test constants below. Spatial weak
derivatives are understood as in the parent proof. We give the
changes needed for its conclusion. No centered moment is assumed.

## 1. Trace differences without a shrinking-domain penalty

Use base units $\sqrt t$ and write $g=\sqrt f$ on a price interval
of length comparable to $w=\tau^a$, with factor coordinate $z$.
Put $F=1+\int|\nabla g|^2$ over that cylinder. For inner slices
with price displacement and factor translation of total size $b\le w$
(up to fixed geometric constants), their difference $D$ satisfies
$$
 \|D\|_2^2\le C b F,\qquad \|D\|_{\dot H^{1/2}}^2\le C F .
$$
To see this subtract the price average $m(z)$ of $g$.
For $g-m$, Poincare in price gives squared bulk norm at most
$Cw^2 F$. Cut off in price with derivative $O(1/w)$, retaining
the inner slices. The resulting full-plane gradient has squared
norm $O(F)$, so the homogeneous trace inequality bounds every
slice in $\dot H^{1/2}$ with this squared cost. Factor translation
in $L^2$ follows by Fourier transformation and price translation
by the fundamental theorem. The average cancels for price shifts.
For a factor shift $b$, $\|m'\|_2^2\le CF/w$; its difference has
squared $L^2$ norm at most $Cb^2F/w$ and squared homogeneous
half-derivative norm at most $CbF/w$ by interpolation. This also
shows that for arbitrary factor shifts the two displayed bounds
hold with an extra factor $C(1+b/w)$ on the right.

Consequently for any fixed finite $p\ge2$ and $0<\theta\le1$,
$$
 \|(f-(1+\theta)\widetilde f)_+\|_p
 \le C_p\theta^{-1} b^{1/p} F(1+b/w).
 \tag{2}
$$
Indeed use the scalar square inequality and interpolate the
difference into $L^{2p}$ using the homogeneous Sobolev inequality
of order $1/2-1/(2p)$. Ordinary density differences in $L^1$
cost $C\sqrt{bF(1+b/w)}$. These estimates average against the
polynomial kernel at width at most $w$ by its finite moments.
In particular (2) controls differences even if the individual
inhomogeneous trace bounds grow as $w$ shrinks.

## 2. Reconstruction at a point

Choose $p>2$ close enough to two that $a/p>\delta$, then
$0<\sigma<a/p-\delta$. For $\tau_n=2^{-n-2}$ choose regular
$s_n\in I_{\tau_n}$ with $F_n(s_n)\le C\tau_n^{-\delta}$ on
the indicated rectangle. Here $F_n$ is the preceding scaled
energy including one. Use physical test radius
$b_n\sqrt t=c_0\tau_n^a\sqrt t/R$ in both variables. For
adjacent dates the smaller spatial rectangle contains the test
support by taking $c_0$ small. At each endpoint apply (2) on
its own rectangle with $\theta=\tau_n^\sigma$.

Between the dates, Section 2 of the parent proof applies in
$L^j$, $j=2,p$, using (2) at threshold two on the larger
rectangle. The normalized bump derivative costs $C/(tb_n^2)$,
and the comparison error inside the parentheses has norm
$C b_n^{1/j}F_n(s)$. Integrating over $I_{\tau_n}$ uses only
(1). Thus either direction of the adjacent comparison has
multiplicative factor at most
$\exp(C(\tau_n^\sigma+\tau_n^{1-2a}))$ and additive excess
$$
 C R^{-1/j}\tau_n^{a/j-\delta-\sigma}.
$$
For ordinary $L^1$ distance the integrated absolute derivative
costs $C\tau_n^{1-2a}$ by normalization and bounded coefficients.
The endpoint costs are at most $C\tau_n^{(a-\delta)/2}$.
All estimates also compare two good dates of the same scale,
with arbitrary fixed enlargement of the good-date constant.

At the first scale the ordinary trace bound is uniform since
the rectangle has fixed width. The summable products and excesses
therefore give a uniform $L^p$ bound at all selected dates.
The $L^1$ distances sum and interpolation gives convergence in
$L^2$. For the limit the distance from the selected slice is
$O(\tau_n^\kappa)$ in $L^1$ with
$\kappa=\min(1-2a,(a-\delta)/2)>0$. The two-sided relative
$L^2$ comparison to that slice costs
$C R^{-1/2}\tau_n^{a/2-\delta-\sigma}$ with fixed threshold.

For identification, use the same normalized price bump at date
$t$ against a fixed smooth compact factor test in base units.
Its expectation differs from that at $s_n$ by at most
$C_{\rm test}\tau_n^{1-2a}$ by the weak equation and doubling.
At $s_n$ remove the price bump by the ordinary shift bound.
At $t$ differentiation of measures identifies the limit for
$q_t$-almost every price, using a countable determining family
and doubling for the bump denominator. This does not require
uniform convergence on a fixed price interval.

## 3. Different centers and the final powers

For two centers at scaled distance $r\le c\tau_n^a$, choose
a single regular date in the intersection of their past intervals
at that scale. The lengths are comparable, so Markov's inequality
on both rectangles gives such a date with both good bounds
enlarged by a fixed factor. By same-scale comparison this choice
can replace either selected date. For factor translations translate
the entire comparison at the second center. Between the two good
slices use Section 1 on the first rectangle. Taking $\tau_n$
comparable to $r$ for small $r$ gives the terminal ordinary
$L^1$ modulus $C r^{\min(\kappa,(1-\delta)/2)}$.
Thus the construction has a continuous price representative.
Alternatively construct first at all centers by the good-date
limits, which are independent of selections by the same-scale
bound. Measurability follows by taking the limit of the normalized
terminal bump integrals for the determining tests.

For $rR$ sufficiently small take $\tau_n$ comparable to $rR$.
The relative $L^2$ excess is bounded by
$$
 C R^{-1/2}(rR)^{\min(a/2-\delta-\sigma,1/2-\delta)}.
$$
For larger $rR$ and small $r$ take the first scale, obtaining
$C R^{-1/2}(1+\sqrt{rR})$. These are precisely the two bounds
needed in the auxiliary exponential test, with a possibly smaller
positive power. Uniform $L^p$, $p>2$, suffices instead of $L^4$
for squared tails by interpolation with Gaussian tail mass.
All ordinary shift costs in the delayed switch still have a
positive power, hence all lower-order derivative terms are
strictly subquadratic. The remainder of the parent argument
applies, including the separate path-law restart.

Condition (1) remains a uniform quantitative restriction on the
reference law. This proof neither obtains it from total integrated
dissipation nor establishes the endpoint $\delta=1/4$. The parent
coefficient and scalar restrictions remain. No Lean check is claimed.
