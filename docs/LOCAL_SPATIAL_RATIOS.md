# Local spatial ratios with arbitrary measurable time dependence

## Result

Use the joint hypotheses of [polynomial windows](POLYNOMIAL_PRICE_WINDOWS.md)
section 2, removing its extra hazard bound. In particular retain the
bounded elliptic joint point setting, bounded drift, ordinary reference
factor transport, monotone Lipschitz representation in a bounded
Lipschitz spatial profile, strip, trace and score assumptions.
Keep (H). On each price ray write $a(t,l)$ in the outward coordinate.
For every $0<\delta<1$ suppose
$$
 \lim_{l\to\infty}
 \operatorname*{ess\,sup}_{s,t\in(0,t_*)}
 \sup_{|w-l|\le l^{1-\delta}}
 \left|\log\frac{a(t,w)a(s,l)}{a(t,l)a(s,w)}\right|=0 .
 \tag{1}
$$
This compares spatial ratios at arbitrary pairs of dates, with no
time modulus. Then joint laws agree at every date and trajectory
laws agree. The proof uses a different deterministic clock and
coordinate for each threshold, solely for the scalar marginal.

For instance take $a(t,x)=A(x)B(t,\log(2+|x-x_0|))$ with both
factors bounded above and separated from zero, $A$ Lipschitz and
$B$ uniformly Lipschitz in the second argument, measurable in time.
Then (1) holds since the contribution of $A$ cancels and the log
coordinate changes by $O(l^{-\delta})$. The fixed spatial factor
can have persistent nonperiodic oscillations. This includes arbitrary
measurable switching between different slowly varying envelopes.
The example checks only the target condition.

## 1. Local reduction to small variance contrast

We prove for every $0<\alpha<1$ on either ray at large $l$
$$
 Q_t(l)\le C_\alpha t l^{-\alpha}q_t(l). \tag{2}
$$
Choose $0<\delta<1$ and $0<\beta<1$ with
$(1-\delta)\beta>\alpha$. Put $D=c l^{1-\delta}$ and
$A_0>2$ a large fixed constant. Choose $c$ small enough that
$A_0c<1/2$. Start at the first hit of $l-D$. On the patch
$[l-A_0D,l+A_0D]$ freeze a reference section
$F(w)=a(s_l,w)/a(s_l,l)$. By Fubini a single date $s_l$ works
for almost all other dates in (1). Extend $F$ by constant
continuation. Use the same continuation for
$a(t,w)/(a(t,l)F(w))$, denoting this ratio by $B(t,w)$.
Then $\widetilde a=a(t,l)F(w)B(t,w)$ equals the original target
on the patch, has common ellipticity and Lipschitz bounds, and
$e^{-\epsilon}\le B\le e^\epsilon$ for all sufficiently large $l$
and almost every date, for any fixed $\epsilon>0$.
In fact the continuation of $\widetilde a$ is just its endpoint
value. All estimates are uniform in the starting date.

Run the extended diffusion for remaining physical duration $u$.
Make the deterministic clock change $d\tau=a(t,l)\,dt$ and use
the increasing coordinate
$$
 z(w)=\int_{l-D}^w F(v)^{-1/2}\,dv.
$$
The resulting variance is $B$ in this coordinate. The drift is
uniformly bounded since $z'$ is Lipschitz with common bounds and
the original drift is bounded. The one-dimensional Itô formula
applies by approximation and absolute continuity of occupation
time in space. The transformed process is Markov by the deterministic
invertible changes and is realized on the original Brownian
filtration after deterministic time change. Its terminal threshold
$r=z(l)$ is comparable to $D$ and duration $T$ comparable to $u$.

## 2. Transfer before using a terminal density estimate

Choose $\epsilon$ so small that
$$
 \beta<(e^{2\epsilon}+
        \sqrt{e^{2\epsilon}(e^{2\epsilon}-1)})^{-1}.
$$
By sections 1 and 2 of [terminal control length](SCALAR_SUFFIX_CONTROL.md),
conditional on the transformed endpoint exceeding $r$, with
probability at least one half its distance below threshold at
time $T-T r^{-\beta}$ is at least $c' r^\xi$ for some $\xi>0$.
Here only the conditional-control part of that proof is used.
It requires bounded drift, variance bounds, the Markov transition
and Brownian representation. The lower transition probability there
uses the Brownian clock bounds. The optional discarded overshoot
event in that proof is unnecessary for the distance estimate.
In particular no derivative of the transformed drift is needed.

For large $l$ the distance exceeds the image length of the last
physical unit. Return to the original coordinate and clock. At
least half the terminal tail of the extended diffusion thus arrives
from below $l-1$ during a final interval of length at most
$C u D^{-\beta}$. Apply the first hit argument at $l-1$ in the
original coordinate, where the extended Lipschitz variance and
signed half-variance drift satisfy the fixed-distance estimate of
[linear excess](LINEAR_EXCESS.md). The extended tail is bounded
by $C u D^{-\beta}$ times its density.

As in [local target patches](LOCAL_TARGET_PATCHES.md), the actual
and extended transitions differ in tail by at most
$C\exp(-c_1(A_0-1)^2D^2/u)$ and in density at the threshold by
at most $C u^{-1/2}\exp(-c_2 A_0^2D^2/u)$. The actual density is
at least $c_3 u^{-1/2}\exp(-C_3D^2/u)$. Choose $A_0$ first so the
error exponents dominate this last cost. All coefficient bounds
are independent of $A_0$. The tail error is then bounded by a
constant times $u D^{-\beta}$ times the actual density, using
$D^\beta/\sqrt u\le D/\sqrt u$ for $D\ge1$. Mixing over the first
hit of $l-D$ and using $(1-\delta)\beta>\alpha$ proves (2).

## 3. Consequence

For every polynomial price window exponent $M$ choose
$3M(1-\alpha)<1$. The last section of
[local target patches](LOCAL_TARGET_PATCHES.md) now applies with
$d_L=L^\alpha$, giving the variance test on that window. Polynomial
localization yields one-time equality and the fixed-coefficient
strip comparison gives equality of the trajectory laws.

The spatial ratio condition is extra. For example arbitrary time
switches between $2+\sin x$ and $2-\sin x$ with both states occurring
on sets of positive time measure violate (1), although the separate
[periodic criterion](PERIODIC_EXTERIOR_TARGET.md) covers that target.
This argument has not derived the joint assumptions from (H), (L),
(C) and has not been verified in Lean.

[Local score and excess](LOCAL_SCORE_EXCESS_TEST.md) gives a separate full-target criterion based on simultaneous high values.
