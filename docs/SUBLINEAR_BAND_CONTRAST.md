# Local contrast on sublinear price bands

Assume (H). In either outward coordinate consider sufficiently
large thresholds $l$. Suppose for each $p<1$ sufficiently close
to one the same-date spatial contrast on
$[l-l^p,l+l^p]$ has limsup at most $4/3$ as $l\to\infty$,
uniformly in essential time near zero. Equivalently for the
argument it suffices to have bands of width $l^{1-o(1)}$ with
this contrast bound, contained in the outward ray and centered
at $l$. The two rays may have different levels. There is no
additional contrast restriction on bounded price intervals.

Then for every fixed $0<\alpha<1/2$,
$$
 Q_t(l)\le C_\alpha t(1+l)^{-\alpha}q_t(l)
$$
away from the initial point. These bounds suffice for the
conditional uniqueness theorem of
[half-power persistence](HALF_POWER_PERSISTENCE.md) under its
remaining assumptions. This relaxes the global contrast restriction
of [endpoint power](SCALAR_ENDPOINT_POWER.md).

## 1. Enter the band from the past

Fix $R>4/3$ and $p<1$ so close to their limiting values that
$\alpha\beta<p$, where $\beta=R+\sqrt{R(R-1)}$.
Take $w=l^p$. Normalize time for this threshold by the infimum
of $a$ over the band as in endpoint power. This deterministic
clock is uniformly comparable to physical time. In normalized
time the variance coefficient lies in $[1,R]$ inside the band
and between fixed global positive bounds everywhere. Write $t$
for the normalized terminal date and $u_0=t l^{-\alpha}$.

Condition on $X_t\ge l$ in outward coordinates. Use the notation
$H,V,d,J$ of endpoint power, including its simultaneous martingale
bounds on $[u_0,t]$. They hold with global constants by global
ellipticity. Also impose $X_t\le l+1$, discarding at most
$C e^{-c/t}$ conditional probability by fixed-distance tail
contraction as in [suffix control](SCALAR_SUFFIX_CONTROL.md).
The good event still has conditional probability at least one half
by the explicit probability margins of endpoint power.

Let $u_b$ be the first backward duration at which the path meets
either $l-w/2$ or $l+w/2$. It exists by continuity and the point
start. For $u\le u_b$ the sharp local energy bound is
$$
 \sqrt{u H(u)}\le d(u)+C\sqrt{uJ}.
$$
To justify the local lower transition probability used here,
start anywhere in the inner half-band. Require the time-changed
Brownian path at clock $u$ to lie between
$d(u)+Bu+2\sqrt{Ru}$ and that number plus $\sqrt u$, with $B$
a global drift bound. Up to clock $u$ require the bridge to stay
within $K\sqrt u$ of its linear interpolation and from $u$ to
$Ru$ require increments to stay within $\sqrt{Ru}$. These two
extra requirements cost a fixed positive factor by Brownian
scaling and independence of the bridge and future increments
from the endpoint. The interpolation plus initial position stays
in the inner half-band up to $O(\sqrt u+u)$, so for large $l$
the process cannot leave the full band before the terminal time:
until a first exit the clock is at most $Ru$. It therefore also
reaches clock $u$ and finishes above the threshold. The negative
log probability is at most $d(u)^2/(2u)+C d(u)/\sqrt u+C$.
Apply the simultaneous clock argument of endpoint power first at
deterministic rational durations with starting price in the inner
half-band, then pass by continuity to $u_b$. No Markov property
at the backward hitting time is needed.

Consider first $u_b<u_0$. Indeed the price martingale oscillation
over the entire last $u_0$ is at most $C\sqrt{u_0J}$ on the same
dyadic maximal event (include this interval explicitly). If
$d(u_0)\ge w/(8\sqrt{R_{\rm glob}})$, with $R_{\rm glob}\ge1$
an upper bound on the ratio of global variance bounds, the desired
distance at $u_0$ already holds and no further argument is needed.
Otherwise the global version of the energy estimate gives
$$
 |X_t-X_{t-u_b}|
 \le \sqrt{R_{\rm glob}}\,d(u_0)+C\sqrt{u_0J}< w/4
$$
for large $l$, by Cauchy-Schwarz on the drift control over the
last $u_0$. This contradicts the displacement at exit.
Here and below $\sqrt{tJ}/w$ tends uniformly to zero for small
$t$ and large $l$.

## 2. Reverse estimate on the random suffix

In the remaining case $u_b\ge u_0$, the upper boundary is
impossible: there $d(u_b)=0$ and the energy and martingale
bounds would give displacement $O(\sqrt{u_bJ})$. Thus the exit
is at $l-w/2$ and $V(u_b)\ge c w$. On $[u_0,u_b]$,
$d(u)\le\sqrt R V(u)+C\sqrt{uJ}$. Apply section 3 of endpoint
power on this pathwise interval with bootstrap
$V(u)\ge b w(u/u_b)^\beta$. The supremum and logarithmic integral
of its error majorant are bounded by
$$
 C_{\beta} b^{-1}\sqrt{tJ}\,l^{-p+\alpha(\beta-1/2)} ,
$$
which tends uniformly to zero since $p>\alpha\beta$.
The same tangent inequality and continuation give
$V(u_0)\ge c w (u_0/t)^\beta=c l^{p-\alpha\beta}$.
Hence $d(u_0)\ge1$ by the local energy bound and Cauchy-Schwarz.
The earlier alternative with large $d(u_0)$ gives this as well.

The first-hit mixture of suffix control now proves the asserted
tail bound. The fixed-distance estimate uses only global bounds
and spatial Lipschitz continuity, uniform under the family of
normalized clocks. Returning to physical time preserves the power.

## 3. Why all strictly smaller powers suffice

The entropy argument uses only polynomial active shells
$L\le s^{-M}$ for a fixed finite $M$ supplied by the unrestricted
growth bound. Choose $\alpha<1/2$ so close to one half that
$M(1-2\alpha)<1-\kappa$. In half-power persistence put
$D=s/L^\alpha$. Its decisive ratio becomes
$$
 \xi=s^{-\kappa}D^2/H=s^{1-\kappa}L^{1-2\alpha}=o(1)
$$
uniformly on those shells. The error comparisons there use
$e=o(1)$ and $\xi=o(1)$, while the two path fractions are both
$O(\xi)$. The smoothing ratio $D/H=L^{1-\alpha}$ still diverges
on escaping shells. Thus the proof applies without an exact endpoint
bound. This corrects the overly restrictive endpoint wording in
the earlier note. One-time equality and the separate trajectory
comparison follow with the same auxiliary inputs.

For instance a target $a(t,x)=2+\sin(\log(1+|x-x_0|))$ has
global ratio three and tends to ratio one on every such sublinear
band, by the mean value theorem. This illustrates only the scalar
assumption. The result does not handle arbitrary (H), and the
joint regularity, score, bounded ellipticity and autonomous
multiplier assumptions remain. No Lean check is claimed.
