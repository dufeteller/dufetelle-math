# Counting moving peaks on unbounded price rays

[Counting by tail drops](RAY_DROP.md) replaces the density ratio in case 2 by a probability estimate and covers some nonseparable targets.

[The entropy barrier](SHELL_BARRIER.md) gives another criterion with only compact mean equicontinuity when arbitrarily distant shells have small time-averaged conditional variance.

## Two conditional path criteria

Keep the bounded model, reference score, strip regularity, matching
initial levels and joint trace assumptions of
[averaged variance](AVERAGED_VARIANCE.md), without its variance test.
Use the smooth multiplier assumptions of [peak duration](PEAK_DURATION.md).
On each outward ray $x\ge a_*>0$ write $n=E_r[V\mid x]$,
$j=E_r[V^2\mid x]$, $D=j/n-n$. Either set of additional hypotheses
below suffices for equality of the original path laws.

1. For the full target (H), assume spatial equicontinuity of
   $n(t,\cdot)$ in the coordinate $(1+x)^{-1}$ for small times
   and vanishing oscillation of $D(t,\cdot)$ over distances at
   most $t$, uniformly on the ray as $t\downarrow0$.
2. Instead assume just $|n_x|\le C_{a_*}t^{-\gamma}$ on the ray,
   $0\le\gamma<1/2$, and the strengthened scalar price bound
   $Q_t(x)\le C_{a_*}t q(t,x)/(1+x)$ there. This case uses no
   spatial or temporal modulus of $j$ and no limiting value of $n$
   at infinity. The price bound is extra under (H). It holds for
   the separable targets of [exponential tilts](TILTED_WINGS.md).

Neither criterion assumes decay of $D$ at infinity. Constants in
the proof can depend on the ray and the fixed height $d>0$.
Apply each hypothesis also on slightly enlarged rays.

## Case 1. One finite family of tests for the entire ray

Use the [squared excess clock](EXCESS_CLOCK.md) at every threshold
$x\ge a_*$. The two spatial moduli required there hold since
$j=n(D+n)$. Uniform localization follows from the tail drop under
(H), with no dependence on the upper endpoint of the ray. In
particular, writing $N,J$ for the excess-weighted moments and
$\tau$ for that clock, one has
$$
 N-n=o(1),\quad J/N-N-D=o(1),\quad
 N_\tau=J/N-N+o(1),\quad |(J/N-N)_\tau|\le C,\quad
 d\tau/dt\ge c/t^2 .
$$
Thus a peak $D(t,x)>d$ forces $n(u,x)-n(t,x)\ge c_d>0$ for
some $u\in[t,t+t^2]$, by keeping the clock increment small and
fixed as in that proof. **No hypothesis on temporal increments is
needed** since we will count the rises.

The coordinate interval $(0,(1+a_*)^{-1}]$ has a finite net of
fixed positive nodes. By spatial equicontinuity, choose them and
fixed smooth tests supported near the corresponding finite prices
so that for each price, one test average $B_\psi$ of
[peak duration](PEAK_DURATION.md) approximates $n$ within $c_d/4$
at both dates. This includes prices arbitrarily far beyond the
last node. Each average has bounded variation on $[s,3s]$ uniformly
in $s$. For every peak start in $[s,2s]$ at least one test therefore
has variation at least $c_d/2$ on $[t,t+4s^2]$. Fubini applied
to the finite sum of variation measures bounds the measure of such
starts by $C_d s^2$. The full-ray slab average of $\sup D$ tends
to zero. This proves the averaged variance test.

## Case 1 extension. Transport only positive increments

Use the full target (H) and retain the other bounded-model hypotheses
and the spatial modulus of $D$ in case 1. Replace equicontinuity in
the reciprocal coordinate by the following two conditions on each
slightly enlarged ray.

* The oscillation of $n(t,\cdot)$ over distances at most $t$ tends
  uniformly to zero. On each compact subinterval the profiles are
  spatially equicontinuous at small times.
* For every $\epsilon>0$ there is a compact subinterval $K$ such
  that for all sufficiently small $t$, all $t\le u\le t+t^2$ and
  each price $x$ on the ray,
  $
  n(u,x)-n(t,x)\le \epsilon+
    \max_{z\in K}(n(u,z)-n(t,z))_+ .
  $

This still proves equality of the one-time and trajectory laws.
Indeed the first condition and the modulus of $D$ give exactly
the two small-scale moduli in the squared excess argument above.
A peak forces an increase of size $c_d$ at its own price. Apply
the second condition with $\epsilon=c_d/4$. The maximum is
positive and attained by continuity, so the increase somewhere
in $K$ is at least $3c_d/4$. A finite family of fixed smooth test
averages approximates the values on $K$ within $c_d/8$ at both
dates by compact equicontinuity. One test thus increases by at
least $c_d/2$. Integrate the variation on the moving time intervals
as in case 1. The choice of maximizing point need not be measurable
since the final bound is a sum over all tests.

A sufficient condition for the second bullet is total boundedness
in the uniform norm of the time functions
$t\mapsto n(t,x)-n(t_*,x)$ on $(0,t_*]$ as $x$ ranges over the ray.
Choose a finite internal net of radius $\epsilon/2$ and enclose
its prices in $K$. Subtract the approximations at the two dates.
The offsets cancel. For instance profiles
$n(t,x)=b(x)+\sum_{j=1}^m f_j(t)g_j(x)$ with bounded time functions
and bounded uniformly continuous spatial functions satisfy both
bullets by total boundedness of the coefficient vectors in finite
dimension. Even a persistent periodic spatial component is allowed.
This example tests the conditions on profiles only. It does not
assert that the nonlinear equation produces such a profile.

The Lean lemmas ray_increment_proxy, ray_offset_cancel and
ray_increment_budget check the transfer and integrated counting
steps. The small-scale moduli and increment condition remain extra
assumptions on the reference solution.

## Case 2. A moving spatial net with a radius-dependent clock

Write $R\le x\le2R$ with $R\ge a_*$, and let $\ell=t/(1+x)$.
The strengthened price bound implies
$Q_t(x+h)\le Q_t(x)\exp(-c h/\ell)$ for $h\ge0$.
At good times $h_{\rm score}(t)\le1/t$ as in
[peak width](PEAK_WIDTH.md), that note's argument gives for
$|z-x|\le (1+x)/2$
$$
 |\log q(t,z)-\log q(t,x)|\le C(1+|z-x|/\ell).
$$
Indeed use the joint score bound on intervals of length between
$t^2/(1+x)$ and one, subdividing longer intervals and enlarging
shorter ones. All points have $1+|z|$ comparable to $1+x$.
The same local derivative estimate for $D$ gives $D(t,z)\ge d/2$
on $[x,x+c_d\ell]$ if $D(t,x)>d$.

The proof with the smooth convex function $\phi(v)=\log(1+e^{Kv})$
in peak duration now works with width $\ell$ and duration
$\epsilon_d\ell^2$. Here are the uniformity details. On the right
the improved exponential tail gives the initial weighted exponential
moment at scale $\ell$ relative to $\ell q(t,x)$. On the left
use the log-density comparison up to distance $(1+x)/2$, then
use total mass one and $q(t,x)\ge c t^{-1/2}
\exp(-C(1+x)^2/t)$. Choosing $K$ large makes the latter cost
bounded by $C\ell q(t,x)$ uniformly. The lower mass bound follows
on $[x,x+\ell]$. Conditional displacement over the subsequent
$\ell^2$ time units has bounded exponential moments in units of
$\ell$. Hence the weighted first moment approximates $n$ with
error $O(t^{-\gamma}\ell)$ plus an exponentially small term for
leaving the enlarged ray. All derivatives in the persistence proof
scale as at most $C/\ell^2$. The curvature-weighted variance stays
positive for duration $\epsilon_d\ell^2$ and forces a rise of
$n$ by a constant $c_d>0$, independent of $R$, within that duration.

For counting use a different observable, the normalized **linear**
excess mean $N_z$ at a fixed net point $z\in[R,2R]$.
With $C_z=E[(X-z)_+]$ in outward coordinates, $P_z=a q/2$
at the threshold and $k_z=P_z/C_z$, the
[linear excess identity](LINEAR_EXCESS.md) gives on $[s,3s]$
$$
 N_z'=k_z(D+n-N_z+O(s/R)),\qquad
 |N_z-n|\le C s^{1-\gamma}/R .
$$
For the latter bound use
$\int_0^\infty h Q_t(z+h)dh\le C(t/R)\int_0^\infty Q_t(z+h)dh$
by integrating the exponential tail drop from each shifted point.
The ratio identity uses $Q_t(z)/P_z\le Ct/R$.
Also $\int_s^{3s} k_z\le C R^2/s$ by the log excess identity
and the Brownian lower bound on $C_z(s)$.
Since $D\ge0$, only the errors can generate negative variation.
Boundedness of $N_z$ then yields
$$
 \operatorname{Var}_{[s,3s]} N_z
 \le C(1+R s^{-\gamma}) .
$$
Here variation means total variation in time, not statistical variance.

Use a net of spacing at most $c'_d s^\gamma$ on this annulus
with at most $C_d(1+R s^{-\gamma})$ points. The gradient bound
and the linear excess approximation transfer each forced rise to a
rise at least $c_d/2$ of the same net observable at both dates.
The duration is at most $C s^2/R^2$. Fubini and the variation
bound give an exceptional time **fraction** on this annulus at
most
$$
 C_d \frac{s}{R^2}(1+R s^{-\gamma})^2
 \le C_{d,a_*}s^{1-2\gamma}
$$
apart from the common bad score times of fraction $O(s^2)$.
The logarithmic number of dyadic annuli up to the moving cutoff
$s^{-m}$ of [finite price moments](WING_MOMENTS.md) preserves
convergence. This proves that test and hence equality at every
date and on trajectory space.

For the stated separable price example, in the Lamperti coordinate
$z$ the marginal density is comparable globally to
$e^{F(z)}g_u(z)$ by the bounded potential formula of exponential
tilts. The primitive $F$ is Lipschitz, $u$ comparable to $t$, and
the coordinate map uniformly bi-Lipschitz. Thus the ratio of
densities at $x+h$ and $x$ on either outward ray is bounded by
$C\exp(C h-c xh/t)$, giving the required tail bound by integration.

The second argument does not infer that stronger tail estimate for
arbitrary (H). Both results retain extra regularity, reference score
and boundedness hypotheses. Lean checks selected scalar and finite
detection inequalities only.
