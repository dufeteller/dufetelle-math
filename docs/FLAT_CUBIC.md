# A flat cubic test and the little-oh estimate on fixed price intervals

[Counting peak times](PEAK_DURATION.md) gives an alternative local result without convergence to a limiting profile.

## Result

Take the bounded smooth-multiplier hypotheses of
[reciprocal tail](RECIPROCAL_TAIL.md) with arbitrary price target
(H). On each compact subrectangle of $(0,\infty)_\theta\times
(0,\infty)_x$ in outward coordinates, make the following additional
assumption about the first conditional moment alone. Every sequence
$s\downarrow0$ admits a subsequence on which $n(s\theta,x)$
converges in measure to a continuous function on the rectangle.
For example local convergence in $L^1$ to a continuous profile
suffices. No convergence rate or regularity of the second moment
is imposed.

Then for any fixed compact interval $I$ in the positive ray,
$$
 \int_s^{2s}\int_I D^2\,dxdt=o(s^2),\qquad
 D=\operatorname{Var}(V\mid X)/n .
$$
This strengthens the big-oh bound at fixed radius. It does not
directly treat moving cutoffs. The profile assumption is not
deduced from (H), (L), (C).

## 1. Stronger scalar dissipation on compact sets

Use $r=sq/Q$ and the scalar equation in reciprocal tail. In
particular, $\iint r^2\le C$ on fixed scaled rectangles, and
$r\ge c>0$ on compact positive rays. We claim in addition
$$
 s\iint |r_x|^2+\iint r^3\le C
$$
locally in scaled time and price. Test
$2r_\theta=\partial_x(s a r_x+s b r-a r^2)$
by $\zeta r$ with a nonnegative smooth time cutoff understood.
Use $\zeta=e^{-Lx}\chi^2$, where $\chi$ increases from zero
to one on a fixed negative interval, stays one through the
rectangle and decreases to zero farther right. The transport
contribution is
$$
 \int \left(\tfrac23 a\zeta'-\tfrac13 a_x\zeta\right)r^3 .
$$
On the right and middle choose $L$ so large that this is bounded
above by $-c\int\zeta r^3$ there. The left transition costs a
constant because $Q$ is bounded below and $q\le C/\sqrt s$
there. The diffusion and bounded $b$ errors cost half the
dissipation plus $Cs\int r^2$ since $|\zeta'|^2/\zeta$ is bounded
on the support. The time cutoff costs $C\iint r^2$. The
regularization justification is the same as for the previous scalar
entropy. In particular $s\iint r|r_x|\le C\sqrt s$ locally.
All estimates can be used on enlarged rectangles by starting with
a still larger positive time strip.

## 2. A covariance that detects the fourth moment

Fix $d>0$ and let
$$
 H_d(z)=(z-\max(-d,\min(d,z)))^3 .
$$
This increasing $C^2$ function and its first two derivatives vanish
for $|z|\le d$. For real $x,y$,
$$
 (x-y)^4\le32(x-y)(H_d(x)-H_d(y))+16d^2(x-y)^2 .
$$
Indeed when $|x-y|\le4d$ use monotonicity. Otherwise the difference
of the unclipped residuals has magnitude at least $|x-y|/2$ and
the same sign. For $a\ge b$, $4(a^3-b^3)\ge(a-b)^3$.

Use any smooth center $k(\theta,x)$ and set
$F=H_d(V-k)$, $N=E[F\mid X]$, $W=E[VF\mid X]/n$.
Conditioning the scalar bound with arguments $V-k,n-k$ and using
Jensen gives
$$
 n^2D^2\le32 n(W-N)+16d^2 nD,\qquad W-N\ge0 .
$$
Here $n(W-N)$ is a covariance. The constant multiplying $d^2$
is independent of the derivatives of the center.

## 3. Vanishing cost of the flat region

Fix a nonnegative smooth space-time cutoff $\psi$ equal to one
on $[1,2]\times I$ and supported in a compact positive rectangle.
Pass to a subsequence with the postulated convergence on this
larger rectangle. For fixed $d$ choose a smooth $k$ uniformly
within $d/3$ of the continuous limit. Keep it fixed along this
subsequence. Under conditional integration against $dy$ and
ordinary $d\theta dx$ on this rectangle, $V-k$ is outside
$[-d,d]$ with vanishing total measure. Indeed the integral of the
conditional variance is $O(s)$ by reciprocal tail, and
$n(s\theta,x)$ converges in measure. Consequently $N,W$ and
the conditional expectations of the absolute values of $H_d'$
and $H_d''$ evaluated at $V-k$ tend to zero in every finite
$L^p$ by boundedness.

Use the same reciprocal-tail test on the joint moment of $F$
in place of $V$. Its price flux is $q a W$. Its conditional
covariation rate $G_F$ with outward price tends to zero in
every finite $L^p$, since every spatial derivative of $F$ carries
$H_d'$ and $k$ is fixed. Twice its conditional drift $f_F$ has
a bounded part and the explicit term $-2 k_\theta E[H_d'\mid X]/s$.
In the identity of reciprocal tail replace $(n,w,G,f)$ by
$(N,W,G_F,f_F)$ and add the time cutoff term. After integrating
in scaled time and dividing by $s$:

* The main term is $\iint \psi a r^3(W-N)/s$.
* The derivative term is bounded by $C_d s\iint r |r_x|=O_d(\sqrt s)$.
* The terms with $r^2$ multiply $N,W$ or $G_F$, hence vanish by
  the $L^3$ bound for $r$ and Hölder.
* The time cutoff costs $C\iint r|N|=o(1)$. The explicit center
  derivative costs $C_{k,d}\iint r E[|H_d'|\mid X]=o(1)$.
  All other terms have a factor $s$ and uniformly bounded integrals.

Thus the nonnegative main term tends to zero. Since $a,r$ are
bounded below on the rectangle, $\iint_{[1,2]\times I}(W-N)=o(s)$.
The fourth moment bound now gives
$$
 \limsup_{s\downarrow0}\frac1s\int_1^2\int_I D^2\,dx\,d\theta
 \le C_I d^2
$$
on the subsequence, with $C_I$ independent of $d$. Take $d$ to
zero **after** the scale limit. The convergent subsequence was
chosen independently of $d$. The subsequence principle and
$dt=s\,d\theta$ prove the claim.

## Consequence and remaining issue

Under the extra score and regularity assumptions in
[peak width](PEAK_WIDTH.md), this implies vanishing slab averages
of the supremum of $D$ on every fixed price interval away from
zero. To get a path theorem it suffices additionally that
$\lim_{R\to\infty}\limsup_{s\downarrow0}\fint_s^{2s}
\operatorname*{ess\,sup}_{x>R}D(t,x)dt=0$ on each ray.
For example this last test holds if the factor oscillation of $V$
vanishes uniformly at large absolute prices, by boundedness away
from zero. The [averaged variance argument](AVERAGED_VARIANCE.md)
then identifies one-time and path laws. This last test is not
automatic for autonomous multipliers. The Lean code verifies
the scalar fourth-moment inequality and its integral form, not
the stochastic argument.
