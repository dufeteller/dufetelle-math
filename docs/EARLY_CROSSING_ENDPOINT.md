# Unit tail power by an early crossing comparison

Under the scalar assumptions of [fast averaging](FAST_CLOCK_AVERAGING.md),
on every fixed polynomial window the endpoint power one holds:
$$
 Q_t(l)\le C_M\,\frac{t}{1+l}q_t(l),\qquad a_*\le l\le t^{-M}.
$$
In fact fix $M>0$. It suffices that the signed primitive in (1)
of fast averaging be $O(t^{1+3M})$ for that window. The proof
uses a single unconditional clock, without reverse integration.

## 1. A clock tolerance adapted to the displacement

Use outward price $X$ starting at zero, the coordinate
$z(x)=\int_0^x m_t(y)^{-1/2}dy$, and the original probability.
Write $Z=z(l)$, so $c l\le Z\le C l$, and
$z(X_s)=B_{A_s}+D_s$ with standard Brownian motion $B$,
$|D_s|\le C_b t$ and $A_s=\int_0^s(a/m_t)(r,X_r)\,dr$.
The Brownian motion can be extended past the terminal clock.
Let $1\le l\le t^{-M}$. For every fixed $K$ there exists a
constant $D$ independent of $l,t$ such that
$$
 \Pr\{\sup_{s\le t}|A_s-s|>D t/l\}\le 2\exp(-K l^2/t). \tag{1}
$$
Indeed the primitive from time zero has supremum at most
$C t^{1+3M}\le Ct/l^3$ by subtracting two terminal primitives.
In the Itô estimate of fast averaging use spatial mollification
radius $1/l$. The primitive and first two spatial derivatives
after mollification are bounded respectively by
$Ct/l^3,Ct/l^2,Ct/l$. The deterministic errors, including the
mollification error for the coefficient integral, cost at most
$C't/l$. The martingale bracket is at most $C''t^3/l^4$.
The maximal exponential estimate proves (1) by enlarging $D$.
Only the initial scalar transition is needed.

## 2. Early arrivals are negligible

Write $Q=Q_t(l)$ and choose $K$ larger than the Gaussian lower
tail exponent plus one, so (1)'s exceptional probability is
$o(Q)$ uniformly. Fix its $D$ before choosing $A>2D$ below.
Restrict first to $l\ge 2A$ and put
$$
 u=At/l,\quad T_-=t(1-D/l),\quad T_+=t(1-(A-D)/l).
$$
Both times are at least $t/2$. On the good event the final clock
is at least $T_-$ and at most $t(1+D/l)$, while the clock by
physical date $t-u$ is at most $T_+$.

Require $B_{T_-}$ to lie in
$[Z+C_bt+2\sqrt t,Z+C_bt+3\sqrt t]$ and the next $2Dt/l$
Brownian increments to have minimum at least $-\sqrt t$.
The increment event has a fixed positive probability by scaling.
On intersection with the good clock event the final price exceeds
$l$. Subtracting the bad clock probability gives
$$
 Q+o(Q)\ge c_0\exp\left(-\frac{(Z+C_bt+3\sqrt t)^2}{2T_-}\right).
$$
No independence from the clock is used.

In contrast, by the reflection principle and $z(l-1)\ge Z-C_1$,
$$
 \Pr(X_{t-u}\ge l-1)\le
 2\exp\left(-\frac{(Z-C_1-C_bt)^2}{2T_+}\right)+o(Q).
$$
Take $A$ large enough to make the threshold positive.
The early exponent minus the final exponent is at least
$$
 \frac{Z^2(A-2D)}{2lt}-C_2(Z+1)/t
 \ge [c^2(A-2D)/2-C_3]l/t .
$$
Here we used $T_\pm\ge t/2$, $T_\pm\le t$, $t\le1$ and the
uniform coordinate bounds, so $C_3$ is independent of $A$.
Choose $A$ to make the bracket positive. It follows that
$\Pr(X_{t-u}\ge l-1)\le Q/2$ at small times uniformly.

## 3. Transfer and scope

At least half the terminal tail therefore comes from paths below
$l-1$ at $t-u$. Mixing over their first subsequent hit of $l-1$
and applying the distance-one estimate of
[scalar suffix control](SCALAR_SUFFIX_CONTROL.md) gives
$Q\le C u q_t(l)$. Bounded distances between $a_*$ and $2A$
use the fixed-distance estimate. This proves the endpoint.

For instance $a(s,x)=2+\sin x\sin(s^{-p})$ for $p>0$ has
primitive discrepancy $O(t^{1+p})$ with $m_t=2$ by substitution
and integration by parts. The estimate applies through $M=p/3$.
This example illustrates the primitive rate only. For the joint
comparison one needs the window to contain the enlarged active
shells, or the estimate on every polynomial window as under the
original fast averaging hypothesis. The argument does not produce
the signed primitive estimate from mere (H). The remaining joint
hypotheses of [half-power persistence](HALF_POWER_PERSISTENCE.md)
are unchanged. No Lean verification is claimed.
