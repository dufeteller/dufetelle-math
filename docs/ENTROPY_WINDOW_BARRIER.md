# An entropy barrier from ordinary spatial transport

## Statement

Use the full target (H) and the bounded elliptic joint point setting
of [integrated shell comparison](INTEGRATED_SHELL_CLOCK.md),
including bounded drift, the monotone Lipschitz representation in
a bounded Lipschitz spatial profile, strip comparison, trace and
exponential reference score inputs. Delete the growing peak width
assumption. Instead assume ordinary uniform Lipschitz continuity
in price of the reference factor law in first Wasserstein distance.
In fact it suffices that the reference mean of the profile is
uniformly Lipschitz and the reference multiplier variance is uniformly
equicontinuous in ordinary price, uniformly at small times.

If the laws differ, their relative entropy at a single date satisfies
$$
 0<E(t)\le \exp(-c t^{-5/3})
 \quad\text{for all sufficiently small }t. \tag{1}
$$
This is a necessary rate for a nonzero difference, not uniqueness.
There is a separate conditional uniqueness result: if the unrestricted
logarithmic production bound from [two growth estimates](TWO_GROWTH.md)
can be taken with coefficient $C_0<5/3$, namely
$$
 -y'\le C+C_0(y+L)/t,\qquad y=1+\log(1/E),
 \tag{2}
$$
then the one-time laws and the trajectory laws agree. Here $L$ has
bounded dyadic averages as there. This improves the sufficient
coefficient threshold one in that argument under the added spatial
and ordering conditions. It does not show that the coefficient is
small for arbitrary model data.

## 1. Frequency of peaks in a growing window

Write $v$ for the reference conditional variance of $V$ and $l$
for outward displacement. For each fixed $a,d>0$ the linear excess
budget in section 3 of integrated shell comparison gives
$$
 \int_s^{2s}\int_{a/2}^{R+1} k v\,dl\,dt\le C_a(1+R)^3,
 \qquad k=aq/(2C_{\rm excess})\ge c_a/s^2.
$$
The lower bound follows directly from the uniform tail-to-density
bound away from the start. Only ordinary spatial equicontinuity is
needed: a peak above $2d$ on $[a,R]$ forces a fixed positive
spatial integral of $v$ on the enlarged interval. Thus the fraction
of dates with such a peak on either ray is at most
$C_{a,d}s(1+R)^3$. The spatial hypotheses follow from the stated
transport bound by testing bounded Lipschitz profiles and their
squares, with the direct spatial variation included.

Take $R(t)=\delta t^{-1/3}$ and let $V_*(t)$ be the essential
supremum of $v$ in this window. For any prescribed $\eta>0$
one can fix $\delta>0$ sufficiently small so that
$$
 \fint_s^{2s}\sqrt{V_*(t)}\,dt\le\eta
$$
on every sufficiently small slab. Indeed the central bound in
[averaged variance](AVERAGED_VARIANCE.md) gives an arbitrarily
small averaged contribution on $l<a$ by first choosing $a$ small.
Next choose $d$ small, then use boundedness on exceptional dates
and the preceding fraction estimate with $R=\delta s^{-1/3}$.
This order of choices allows a fixed, positive window prefactor
even at the critical exponent.

## 2. A backward invariant region

If a difference exists, the fixed-coefficient strip and trace
arguments of two growth estimates give $0<E<1$ and $y\ge c_0/t$
on an initial interval. Consider only dates where
$$
 y(t)\le A t^{-5/3}. \tag{3}
$$
The Gaussian price tail outside $R(t)$ is at most
$C\exp(-c_1\delta^2 t^{-5/3})$. Choose
$0<A<c_1\delta^2/2$. Exactly as in
[polynomial localization](POLYNOMIAL_PRICE_WINDOWS.md), the outside
production divided by $E$ is then at most $C(1+L)$: use
$E\ge\exp(1-A t^{-5/3})$ only at dates satisfying (3).
Inside apply the fixed-tilt variance transfer of averaged variance.
For every fixed $u\ge1$ this gives
$$
 -y'\le C(1+L)+k_*(t)(y+B)/t,\qquad
 k_*=C_*(u^{-1/2}+e^{u/2}\sqrt{V_*}).
$$
The nonnegative $B,L$ have bounded dyadic averages. Choose $u$
large and then $\eta$ small so that for some $0<\beta<1$,
$\int_s^{2s} k_*(t)\,dt/t\le\beta\log 2$ for all sufficiently
small $s$. This determines $\delta$ and then $A$. The function
$k_*$ is bounded, so any partial interval has
$\int_t^b k_*\,ds/s\le C+\beta\log(b/t)$ by dyadic subdivision.

On every interval $[t,b]$ contained in (3), backward Grönwall
therefore gives
$$
 y(t)\le C_2(b/t)^\beta(y(b)+1).
$$
Indeed the inhomogeneous integral after factoring out $(b/t)^\beta$
is bounded by a constant times
$\int_t^b(s/b)^\beta(1+L+B/s)\,ds$, uniformly bounded by summing
a geometric series over dyadic subintervals.

Suppose at any sufficiently small $b$ one had
$y(b)+1\le A b^{-5/3}/(2C_2)$, with $C_2\ge1$.
Then (3) is strict at $b$, and throughout its backward connected
interval the last estimate implies
$y(t)\le (A/2)t^{-5/3}(t/b)^{5/3-\beta}$.
By continuity it cannot reach the boundary at a positive left
endpoint. Thus the estimate holds down to zero, contradicting
$y(t)\ge c_0/t$. This proves (1) at every sufficiently small date,
not merely along a sequence.

## 3. Consequences and limits

Under (2), choose $\max(C_0,0)<\gamma<5/3$. Backward integration
from a fixed positive date gives $y(t)\le C t^{-\gamma}$ using
the same dyadic summation. This contradicts (1). Entropy zero
identifies the joint laws at each date, and fixed-coefficient
comparison on positive strips followed by continuity at the start
identifies trajectory laws. Without (2) with this coefficient,
the preceding barrier alone is compatible with a nonzero difference.

More generally if a fixed-height peak on each dyadic shell has
width at least $c_d L^\alpha$ with $0<\alpha<3/4$, under the
ordinary transport hypothesis one may use the
[excess flux estimate](EXCESS_LEVEL_FLUX.md).
The exceptional fraction up to radius $R$ is at most
$C_{a,d}s(1+R^{3-4\alpha})$ by geometric summation.
The same proof gives exponent $1+2/(3-4\alpha)$ in both the
barrier and the strict coefficient threshold. This does not
remove the regularity and score assumptions, and is an analytical
argument without Lean verification.

[Local target patches](LOCAL_TARGET_PATCHES.md) removes the coefficient restriction under spatial decay of the target slope.
