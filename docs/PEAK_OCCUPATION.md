# A common spatial resolution for peak occupation

Use the autonomous assumptions of [truncated peak motion](TRUNCATED_PEAK_MOTION.md)
and its range
$$
 s^{1-\kappa}L^{2-3\alpha}=o(1) \tag{1}
$$
uniformly over the polynomial window under consideration.
Write $H=s/L$, $D=s/L^\alpha$. The compact piece separated from
the initial price uses $L=1$ with adjusted constants.

Fix a height $d>0$. Outside a common vanishing fraction of the
slab, the fraction of dates with a peak of height $d$ **anywhere**
in a given interval of length $\delta=c_d s^\kappa$ inside the
shell is at most
$$
 C_d s^{1-\kappa} L^{1-2\alpha}. \tag{2}
$$
This bound requires no trajectory selection. More generally the
truncated motion estimate of the linked note holds with
$\delta=c_d s^\kappa$ in place of $c_d s^\kappa H^2/D^2$.
The improvement is relevant precisely when $D/H$ grows.

## 1. A fixed increase on a price interval

We detail why the shorter range of the original
[backward persistence proof](BACKWARD_PEAK.md) is unnecessary
for its fixed-increase step. On the full enlarged shell and slab
the power tail bound gives $U\le C D$, $g\le C D k$ and
$1/k\le C D^2$. Thus the errors in the excess mean identity satisfy
$$
 |N-n|\le C s^{-\kappa}D,\qquad
 |N_t-kv/n|\le C s^{-\kappa}Dk .
$$
At a good peak put $B^2=C(t,l)/q_t(l)$, using $C(t,l)$ for
linear excess. As before $cH\le B\le C_1D$. In the short transfer
step the needed comparisons are
$$
 s^{-\kappa}D=o(H^2/B^2),\qquad
 s^{-\kappa}B=o(H^2/B^2).
$$
Both follow from (1). Indeed $s^{-\kappa}D^3/H^2=
s^{1-\kappa} L^{2-3\alpha}$. The short integrated clock remains
bounded. Therefore the displaced transfer and the backward
cutoff argument of the linked proof apply without further changes.
They yield an integral of $kv$ bounded below by a fixed positive
constant at a threshold within $O(B)$ of the peak, on a backward
interval of length $\epsilon_d B^2$ ending in $[t,t+H^2]$.
For bounded $B/H$ use the original peak and the short interval
itself, which has the same fixed lower bound.

Enclose all such intervals for one shell in
$J_t=[t-K_d D^2,t+H^2]$ with fixed sufficiently large $K_d$.
Require the scalar good-date ratio estimate at its left endpoint.
There is only one shift per shell, so the discarded slab fraction
is $O_M(\sqrt{s}(1+|\log s|))$ in addition to the original bad
dates. On every fixed threshold of the enlarged shell the scalar
convolution argument of backward persistence gives
$\int_{J_t}k\le C_d(1+D^2/H^2)$. Therefore the integrated mean
error is $o(1)$ by (1). Since $kv$ is nonnegative the enlargement
preserves the lower bound. It follows that $n$ increases by a
fixed positive amount over $J_t$ at the displaced threshold.
As $B=O(D)=o(s^\kappa)$, spatial Lipschitz continuity at both
endpoints and the reverse excess estimate give
$$
 \int_{J_t}k(u,z)v(u,z)\,du\ge c'_d
 \quad\text{for every }|z-l|\le 2c_d s^\kappa . \tag{3}
$$
Choose $c_d$ sufficiently small, independently of the shell.

## 2. Counting without tracking the peak

Fix any interval as in (2) and use its midpoint for $z$.
For every good peak date in the interval, (3) holds at this
same price. Integrate in starting dates. A given time is counted
for at most $C_d D^2$ units of starting dates. The fixed-price
budget of [variance along levels](VARIANCE_ALONG_LEVELS.md) gives
$\int_{s/2}^{3s}kv\,du\le C s^{-\kappa} L$ by a finite slab cover.
Dividing by $s$ proves (2). This bound allows arbitrarily rapid
switching among prices within the interval.

For the motion version choose dates separated by $|J_t|$ using
maximal packing. Their enlarged intervals have disjoint interiors.
Use the staircase of truncated peak motion at resolution $\delta$,
resetting at the **left endpoints** of selected intervals. These
are scalar good dates by construction. The total jump length is
at most $2T_\delta$ and the number of jumps at most $T_\delta/\delta$.
The same log excess, $U$ and $N$ telescoping applies since
$D/\delta=o(1)$. Each selected interval costs a fixed amount by
(3), so the number is at most $C_d s^{-\kappa}(L+T_\delta)$.
Multiplying by $2|J_t|/s$ proves the claimed motion estimate.

## 3. A necessary spatial spread

Let $N_L$ count intervals of length $\delta$ covering the union
of peak locations on good dates in a shell. If $\alpha\ge2/3$
and a nonzero difference persists, polynomial localization as in
the linked proof forces along some shrinking slabs
$$
 \sum_{\rm rays,shells} N_L L^{1-2\alpha}
 \ge c_d s^{-(1-\kappa)} .
$$
In particular the union requires at least this order of magnitude
of intervals in total. A peak moving repeatedly between a bounded
number of locations cannot suffice, regardless of its total
variation. Covering each full shell by $O(L/s^\kappa)$ intervals
still recovers only the previous finite window condition
$2M(1-\alpha)<1-2\kappa$. The required spread has not been
excluded for larger windows. No Lean verification is claimed.
