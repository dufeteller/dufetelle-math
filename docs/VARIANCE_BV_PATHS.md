# Variance on arbitrary bounded-variation price paths

Keep the autonomous assumptions of [variance along levels](VARIANCE_ALONG_LEVELS.md)
and use either outward coordinate. Remove the sign condition on
the change in excess. Allow a threshold $l:[s,2s]\to[L,2L]$
of total variation $T$, including jumps and arbitrary reversals,
where $L\ge1$. Set $H=s/L$, $D=s/L^\alpha$ for any available
scalar tail exponent. For a compact ray interval away from zero
use $L=1$ with adjusted constants.

For each $d>0$ there are common good dates of asymptotically full
slab fraction such that
$$
 \frac{|\{t\ {\rm good}:v(t,x_{l(t)})\ge d\}|}{s}
 \le C_d s^{1-\kappa} L^{2-3\alpha}(1+T/L). \tag{1}
$$
The good dates are independent of the path and may be taken
simultaneously on any prescribed polynomial price window.
Thus for $T=O(L)$ all polynomial windows are allowed if an
exponent $\alpha\ge2/3$ is available. For $\alpha<2/3$ one can
take $M(2-3\alpha)<1-\kappa$ on $L\le s^{-M}$.
This improves the freedom of motion at the cost of a weaker
power than along excess levels.

## 1. A staircase sampled only on good dates

At good dates the conditional variance oscillation on distances
$\delta_d H$ in the shell is below $d/2$ for some fixed
$\delta_d>0$. This is the short-scale equicontinuity argument
of [peak persistence](VARIANCE_PEAK_PERSISTENCE.md), using only
the Gaussian mixture approximation and the initial scalar ratio
bound. Also the scalar log increment bound of conditional translations
holds, giving $C\ge cH^2q$ at all enlarged shell thresholds.
Consequently $g=Q/C\le C_1/H$ there by $g^2\le C_2 k$ and
$k=aq/(2C)$.

Partition time by the integer part of accumulated variation divided
by $\delta_d H$. These are ordered intervals, some possibly empty.
On each containing good dates choose one good sample and take its
threshold as the constant position. The number of pieces used is
at most $1+T/(\delta_d H)$, and the sum of successive position
changes is at most $T$. Extend across gaps by keeping the preceding
position until the first good date of the next piece, using its
infimum if necessary. At such an infimum the same spatial log excess
bound holds by time continuity of $C$ at fixed thresholds and
passage to the limit in the log increment inequality. Extend the
first and last positions to the slab endpoints. Singleton dates
and partition endpoints are irrelevant for integration.
The staircase therefore detects every good peak up to null dates
at height at least $d/2$. The construction also works on a
prescribed subset of dates in the shell if only the variation of
the sampled values on that subset is bounded.

## 2. Summing fixed-threshold budgets

All integrals below follow the staircase with the jump instants
omitted. Since $b=C_t/C\ge k/2$, telescoping log excess on the
pieces gives
$$
 \int k\le C_3(L^2/s+T/H).
$$
The endpoint contribution follows from the Gaussian lower bound,
and each jump of size $a$ contributes at most $C_1a/H$ by the
good-date spatial log excess bound. Consequently
$\int g\le C_4 L\sqrt{1+T/L}$ by Cauchy-Schwarz.

Write $U=J/C$ for the normalized half squared excess and $N$ for
the excess-weighted multiplier mean. At every date $U\le C_5 D$
by the scalar tail estimate. From the fixed-threshold identity
$U_t=J_t/C-bU$ and $|J_t|/C\le C_6(1+g)$,
$$
 \int kU\le C_d\{D(1+T/H)+s+\int g\}.
$$
Here the finitely many resets cost at most twice the uniform
bound on $U$ per reset. For $N$ a jump of size $a$ costs at most
$C_7s^{-\kappa}(a+D)$ by the spatial estimate on $n$ and
$|N-n|\le C_8s^{-\kappa}U$. Integrate
$N_t=k(v/n+n-N)+O(1+g)$ on the pieces to obtain
$$
 \int kv\le C_d s^{-\kappa}
 [1+T+D(1+T/H)+L\sqrt{1+T/L}]
 \le C_d' s^{-\kappa}L(D/H)(1+T/L).
$$
On detected dates $kv\ge c_d/D^2$ by the integrated scalar
power tail bound. Multiplication by $D^2/s$ proves (1).

## 3. A necessary motion condition for a nonzero difference

Under the retained entropy hypotheses, if the two laws differ,
polynomial localization supplies some fixed $a_*,M,d>0$ and
shrinking slabs with a positive fraction of dates having peaks
above $d$ on $a_*\le l\le t^{-M}$. Choose a threshold at height
at least $d/2$ on each such date, for example by countable dense
selection using spatial continuity on enlarged windows.
On each ray and dyadic shell write $T_L$ for the variation on
the selected dates in that shell alone. Infinite variation is
allowed. Applying (1) to that subset and summing gives
$$
 \sum_{\rm rays,shells} L^{2-3\alpha}(1+T_L/L)
 \ge c_d s^{-(1-\kappa)}
$$
along those slabs, including a compact piece with $L=1$.
In particular for $\alpha\ge2/3$ the largest normalized variation
must grow at least as fast as $s^{-(1-\kappa)}/(1+|\log s|)$.
This is a restriction on every selection, not an upper bound
on the motion of actual peaks. No bounded-variation selection
has been derived from the primitive hypotheses. No Lean check
is claimed.
