# Reaching the half-power scalar tail condition

Use the autonomous bounded elliptic hypotheses of
[path cost entropy](PATH_COST_ENTROPY.md), including the joint point,
smooth positive multiplier bounded above and away from zero, full
spatial primitive, global score, trace and strip inputs, and the
reference first mean bound with $\kappa<1/2$. Replace its tail
requirement by the scalar estimate on each outward ray
$$
 Q_t(l)\le C_{a_*}t(1+l)^{-1/2}q_t(l),\qquad l\ge a_*>0. \tag{1}
$$
Then the joint laws agree at each date and the retained strip
argument gives trajectory equality. As shown in [sublinear band contrast](SUBLINEAR_BAND_CONTRAST.md),
a family of bounds with powers approaching one half from below also suffices.

## 1. A clock estimate on short windows

On the shell and enlarged slab of [short flux chords](SHORT_FLUX_CHORD.md)
put $H=s/L$, $D=s/\sqrt L$, $e=s^{-\kappa}D$ and
$W=c_d\min(D,H/\sqrt e)$. The decisive ratio is
$$
 \xi=s^{-\kappa}D^2/H=s^{1-\kappa}.
$$
In particular $e=o(W^2/D^2)$, since $eD^2/W^2$ is bounded by
$C_d(e+\xi^2)$. We first work along shells with $L\to\infty$,
so $W/H\to\infty$.

Take good starting dates $t$ as in short flux chords and require
also the scalar good-date log increment bound at $t-W^2$.
This costs a vanishing fraction simultaneously on any polynomial
window by the translated Markov estimate of
[backward persistence](BACKWARD_PEAK.md). On $J=[t-W^2,t+H^2]$
and every fixed threshold in the enlarged shell, that note's
scalar convolution estimate gives
$\int_J k\le C(1+W^2/H^2)$.
The ordered transition estimate $g^2\le Ck$ of
[variance along levels](VARIANCE_ALONG_LEVELS.md) thus yields
$\int_J g\le C W^2/H$ by Cauchy-Schwarz.

Apply the [second excess budget](SECOND_EXCESS_BUDGET.md)
at this threshold on $J$ alone. Since $U\le CD$,
$\int_J kU\le C(D+W^2/H)$. Integrating the identity for $N$
and using $|N-n|\le Cs^{-\kappa}U$ gives
$$
 \left|n(\sup J,z)-n(\inf J,z)-\int_J kv/n\right|
 \le C s^{-\kappa}(D+W^2/H)=o(W^2/D^2). \tag{2}
$$
The second term divided by $W^2/D^2$ costs only $C\xi$.
Using the supremum of $U$ inside the time integral would not
give this estimate.

## 2. Two types of peaks

At a peak of height $d$ let $q_0=q_t(l)$ and
$B^2=C(t,l)/q_0$. All constants below may depend on $d$.
In the first case $H^2/B^2\ge K_d e$, take the original short
interval $[t,t+H^2]$. The change in $n$ at the peak is bounded
below by $c_d' H^2/B^2-O(e)$ by short persistence. On that
interval $\int k\le C$ throughout the enlarged shell, so the
mean error at each threshold is $O(e)$. Spatial transfer over
distance $D$ also costs $O(e)$. Choosing $K_d$ large enough
gives at every threshold $|z-l|\le D$
$$
 \int_t^{t+H^2}kv(u,z)\,du\ge c_d'' H^2/D^2 . \tag{3}
$$

In the second case $H^2/B^2<K_d e$, use the chord argument
of section 2 of short flux chords with this fixed $K_d$ and then
choose $c_d$ small enough. It gives
$\int_t^{t+H^2}q_u(z)v(u,z)\,du\ge c H^2q_0$
on $I=l+[W/8,W/4]$. Thus at some $\tau_0$ in that time interval
$$
 \int_I q_{\tau_0}v\ge cWq_0 .
$$

## 3. Backward persistence on the chord width

Set $I'=l+[W/16,W/2]$. For $0\le\tau_0-u\le W^2$,
$$
 \Pr(Z_u\in I')\le C Wq_0, \tag{4}
$$
where $Z$ is outward displacement. Indeed every starting point in
$I'$ has probability bounded below to end in $l+[0,W]$ at $\tau_0$
by the scalar Gaussian lower transition bound (integrate over a
small multiple of the diffusion length). This is a statement about
the scalar Markov realization of the price marginals only. At
$\tau_0$ the outward short convolution estimate bounds the density
on this larger interval by $Cq_0$. This proves (4) without paying
$B^2/W$ in place of $W$.

Use a smooth cutoff supported inside $I'$ equal to one on $I$,
with derivatives of orders one and two bounded by $C/W$ and
$C/W^2$. Test against the cutoff times $(V-m)^2$ for each fixed
center in the multiplier range interval. The terminal expectation
is at least $cWq_0$ by variance minimization. The absolute generator
integral per unit time is at most $Cq_0/W$ by (4).
Consequently for $u\in[\tau_0-\epsilon_d W^2,\tau_0]$ with
$\epsilon_d$ sufficiently small, the expectation is still at least
$cWq_0/2$ uniformly in the center. Now take $m=n(u,l)$ and use
the spatial bound, losing at most $C(s^{-\kappa}W)^2Wq_0$.
This proves $\int_{I'}q_u v\ge c'Wq_0$ throughout this interval.

For these dates and prices $C(u,z)\le C(t+H^2,l)\le C'B^2q_0$
by monotonicity and the short scalar bound. Therefore some threshold
in $I'$ satisfies $\int_J kv\ge c W^2/B^2\ge c'W^2/D^2$.
By (2) the change of $n$ there has this lower bound up to a constant.
Transfer it to any $|z-l|\le D$ at cost $O(e)=o(W^2/D^2)$.
Apply (2) in reverse to get
$$
 \int_J kv(u,z)\,du\ge c_d''' W^2/D^2 . \tag{5}
$$

## 4. Path occupation and entropy

For paths of variation $O(L)$ detect peaks within $D/16$.
Pack the two classes separately at spacing $H^2$ and $W^2+H^2$
respectively. Use the staircase of [truncated motion](TRUNCATED_PEAK_MOTION.md)
tracking the path at selected dates, resetting at distance $D/4$.
For the second class place each reset at the left endpoint of $J$.
These are scalar good dates. The selected integration intervals
are disjoint within each class. The staircase stays within $D$
of the corresponding peak on its integration interval. There are
$O(1+L/D)$ jumps of total length $O(L)$, so the telescoping
budget is $O(s^{-\kappa}L)$ for each class.
Equations (3) and (5), with their respective packing lengths, both
give the same fraction bound
$$
 C_d s^{-1-\kappa} L D^2=C_d s^{1-\kappa}.
$$
Add the common discarded dates only once.

Use a sufficiently small multiple of the minimum $D$ on the
finitely many comparable active shells as the detection and
smoothing scale in section 4 of short flux chords. The smoothing
cost is negligible since $D/H=\sqrt L\to\infty$. Bounded active
shells use the original fixed spatial resolution as in that note.
This proves the same entropy slab contradiction and hence the
two law conclusions. The proof is analytical, not Lean verified.
It does not give (1) for arbitrary (H) or remove the remaining
auxiliary assumptions.
