# A necessary long shoulder in the scalar density

Use the autonomous hypotheses of [endpoint frequency](ENDPOINT_PEAK_FREQUENCY.md).
Choose a global scalar tail power $0<\alpha<1/2$ and the same
escaping radii and annuli as there. For a tested radius $L=R_*$
on a slab $[s,2s]$ set
$$
 H=s/L,\quad D=s/L^\alpha,\quad e=s^{-\kappa}D,\quad
 W=\min(D,H/\sqrt e).
$$
Both $W/H$ and $D/H$ diverge uniformly on those radii.
In each outward coordinate use the same triple cell endpoints
$l_-<l_+$. The following **scalar-only** mark can replace the
event in the necessary frequency theorem, for some fixed
$\delta,c_1,c_2>0$:
$$
 q_t(l_-)\ge e^\delta q_t(l_+),\qquad
 q_t(l_++c_1 W)\ge c_2 q_t(l_+). \tag{1}
$$
Here $e^\delta$ denotes the exponential. Use path detection
distance $D/100$ instead of $\sqrt s$ and the same kinetic
bound and lower frequency conclusion. In particular at these
cells the outward scalar tail satisfies
$$
 Q_t(l_+)/q_t(l_+)\ge c_3 W .
$$
The first density drop occurs over distance comparable to $H$,
whereas the second test is over a diverging multiple of $H$.
The joint comparison assumptions are still needed for this
necessary condition.

## 1. Use the finer detection resolution

The endpoint frequency proof allows any fixed small multiple
of $D$ as detection distance. In its value argument convolve
at a smaller fixed fraction of that distance using the squared
kernel of [short flux chords](SHORT_FLUX_CHORD.md). The normalized
second derivative cost is $O(s/(YD^2))=O((H/D)^2)=o(1)$.
Its price derivative is polynomially bounded. Keep both original
marks for the moment, with detection distance $D/200$.
Thus at $l=l_+$ there is a variance peak of height at least the
variance increment threshold. The path comes within $D/100$
of this peak for large radii since the cell diameter is $O(H)$.

## 2. The short-excess alternative has negligible occupation

Let $B^2=C(t,l)/q_t(l)$ for linear excess $C$ and retain
the common good dates. In the first case of short flux chords,
$H^2/B^2\ge K_d e$, the short mean change is at least $c_d K_d e$
after absorbing the $O(e)$ error. By increasing $K_d$ first,
the spatial mean bound and reverse estimate give
$\int_t^{t+H^2}kv(u,z)\,du\ge c_d e$ for every $|z-l|\le D$.
Here $K_d$ is a fixed constant and $d$ the original variance
threshold. The bounds hold uniformly on the fixed enlarged
annulus, with its constants included in the choice of $K_d$.

Pack such dates at spacing $H^2$. Track the path by the staircase
of [truncated motion](TRUNCATED_PEAK_MOTION.md) with reset distance
$D/4$. Its variation is $O(L)$ by the kinetic bound, it has
$O(1+L/D)$ jumps and the budget is $O(s^{-\kappa} L)$.
At each chosen interval the tracked position is within $D$ of
the peak. Hence the fraction of these dates is bounded by
$$
 C_d H^2 s^{-\kappa} L/(se)=C_d H/D=o(1).
$$
Use the signed coordinate separately on each ray. No condition
$s^{-\kappa}D=o(H^2/D^2)$ was used in this case.

## 3. Transfer the chord back to the starting date

In the remaining case the second part of short flux chords
yields, at $z=l+c_4 W$ for a fixed sufficiently small $c_4>0$,
$$
 \int_t^{t+H^2}q_u(z)v(u,z)\,du\ge c_5 H^2 q_t(l).
$$
Bounded variance gives a date in this interval with density at
least $c_6 q_t(l)$ at $z$. Put $z_0=l+c_4 W/2$. The scalar
Gaussian convolution bound for $0<u-t\le H^2$ gives
$$
 q_u(z)\le C_7 q_t(z_0)+o(q_t(l)).
$$
Indeed for starting prices above $z_0$ use ordered transition
ratios $q_t(y)\le C_8q_t(z_0)$. Between $l$ and $z_0$ the same
bound relative to $l$ and the Gaussian tail cost
$C q_t(l)\exp(-c W^2/H^2)$. At inward distance $r$ use the
good-date ratio $C\exp(Cr/H+Cr^2/s)$ against the Gaussian
kernel at distance $r+c_4 W$. Absorb the quadratic term since
$H^2/s=o(1)$ and complete the square in $r$, obtaining the
same vanishing bound. The initial date itself is covered by
ordering. Thus $q_t(z_0)\ge c_2 q_t(l)$ and (1) follows.
Ordering once more bounds the density from below by a fixed
multiple of $q_t(z_0)$ throughout $[l,z_0]$, giving the tail
bound stated above.

The lost dates have vanishing fraction uniformly over paths and
tested radii, so the original positive occupation threshold may
be halved without changing the lower frequency conclusion.
The argument has not excluded these scalar configurations for
arbitrary (H) and has not been verified in Lean.
