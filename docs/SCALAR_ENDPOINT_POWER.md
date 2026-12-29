# Endpoint power from the scalar control clock

For a target satisfying (H), let $R>1$ be any finite upper bound
on the **same-date** spatial ratio
$$
 \mathop{\rm ess\,sup}_{0<t<t_0}
 \frac{\sup_x a(t,x)}{\inf_x a(t,x)} .
$$
Set $\beta=R+\sqrt{R(R-1)}$ and $\alpha=1/\beta$.
Then the scalar tail bound on either outward ray, away from
the starting point, holds at the endpoint:
$$
 Q_t(l)\le C t(1+l)^{-\alpha}q_t(l).
$$
In particular the [half-power argument](HALF_POWER_PERSISTENCE.md)
applies for same-date ratio at most $4/3$ including equality,
with its other joint assumptions unchanged.

## 1. Normalize time

Set $m(t)=\inf_x a(t,x)$, measurable by taking the infimum over
rational prices. The deterministic clock $\int_0^t m(s)\,ds$ is
bi-Lipschitz. In that clock the log price has variance coefficient
$a/m$ and drift minus half that coefficient (opposite drift for
the reflected displacement). Thus the scalar law is covered by
the original hypotheses with bounds $1,R$. The clock is comparable
to physical time and the density and tail values at corresponding
dates agree. Only the scalar estimate needs this change of clock.
Below $t$ denotes normalized time.

## 2. Square-root error instead of fixed multiplicative slack

Use the conditioning, control length $V$, energy $H$, martingale $M$,
distance $d$ and $J=1+\log(2+l^2/t)$ of
[scalar suffix control](SCALAR_SUFFIX_CONTROL.md). For $l\ge1$,
on an event of conditional probability at least $1/2$,
simultaneously for $tl^{-\alpha}\le u\le t$,
$$
 \sqrt{uH(u)}\le d(u)+C\sqrt{uJ},\qquad
 d(u)\le\sqrt R\,V(u)+C\sqrt{uJ},\qquad V(t)\ge c l. \tag{1}
$$

Here are the details of the sharper first inequality. The Brownian
clock lower-tail construction of section 1 of scalar suffix control,
with lower clock $u$, gives
$$
 -\log\Pr(X_t\ge l\mid X_{t-u})
 \le d(u)^2/(2u)+C d(u)/\sqrt u+C .
$$
Indeed require the clock Brownian value at $u$ to lie in a
$\sqrt u$-wide interval starting at $d(u)+Bu+2\sqrt{Ru}$
and control its subsequent negative excursion up to $Ru$.
Integrating the minimum Gaussian density on the interval gives
the stated bound.

As in the linked proof discard probability at most $1/10$ to
restrict the martingale clock to $[0,N]$ with $N=C(1+l^2/t)$.
Outside another event of probability at most $1/10$, every clock
increment of length $h$ there has absolute Brownian increment
at most $C\sqrt{(h+1)J}$. For integer endpoints this follows
by a Gaussian union bound over $O((N+2)^2)$ pairs. Bound the
oscillation on every unit interval by the reflection bound and
round endpoints to integers. This estimate is simultaneous and
does not condition on the random terminal clock. The log density
identity (2) of scalar suffix control now gives, with
$x=\sqrt{H(u)}$, $z=d(u)/\sqrt u$,
$$
 x^2\le z^2+C(z+1)+C(x+1)\sqrt J .
$$
For $x>z$ and $x+z\ge1$, divide by $x+z$ to get
$x-z\le C'\sqrt J$. The other cases are immediate.
Use the identity first at rational durations and then continuity
of $H,d$. The simultaneous price martingale bound from the linked
proof costs at most another $1/10$ and gives the two remaining
estimates of (1), since $\sqrt{tJ}/l$ is uniformly small. That
dyadic argument only counts $O(1+\log l)$ intervals and is
unchanged at the endpoint.

## 3. Integrate the error down to the endpoint

Where $V>0$, put $E=uH/V^2$, $w=uV'/V$,
$\delta=\sqrt{uJ}/V$ and $k=2\beta/R-2>0$. Then
$1\le E\le(\sqrt R+C\delta)^2$ by (1). Where $\delta\le1$,
$$
 \frac{d\log E}{d\log u}=1+w^2/E-2w
 \ge k(w-\beta)-C_R\delta .
$$
Indeed minimize $1+w^2/E-(2+k)w+k\beta$ over $w$.
Its minimum is $1+k\beta-E\beta^2/R^2$, zero at $E=R$
by the root equation. This avoids multiplying the error by
an uncontrolled squared derivative.

Fix a sufficiently small constant $b>0$ and bootstrap
$V(u)\ge b l(u/t)^\beta$ backwards from $t$. On any such
interval above $u_0=t l^{-1/\beta}$,
$$
 \delta(u)\le\frac{\sqrt{tJ}}{b l}(u/t)^{1/2-\beta},
 \qquad
 \sup\delta+\int_{u_0}^t
 \frac{\sqrt{tJ}}{b l}(u/t)^{1/2-\beta}\frac{du}{u}
 \le C_{\beta} b^{-1}\sqrt{tJ}\, l^{-1/(2\beta)} .
$$
The supremum here is only on the bootstrap interval. The right
side tends uniformly to zero since $J\le C(1+|\log t|+\log l)$.
Integrate the differential inequality from $u$ to $t$, using
$\log E(t)-\log E(u)\le\log((\sqrt R+C)^2)$. This yields
$V(u)\ge c_R l(u/t)^\beta$ with $c_R>0$ independent of $b$
once the integral error is at most one. Choose $b<c_R/2$
and below half the starting constant in (1), then take $t$
sufficiently small. Continuity rules out a first contact.

## 4. A fixed distance suffices

Choose $A\ge1$ fixed so $b A^\beta\ge3$. For $l\ge A^\beta$
use $u_*=At l^{-1/\beta}\le t$. Cauchy-Schwarz and (1) give
$$
 d(u_*)\ge V(u_*)-C\sqrt{u_*J}\ge1
$$
for small times uniformly. Thus at least half the conditioned
paths start the final interval below or at $l-1$. The same
first-hit mixture and fixed-distance density comparison as in
section 3 of scalar suffix control give $Q_t(l)\le C u_*q_t(l)$.
Bounded distances away from zero use the fixed-distance estimate
directly. Returning to physical time proves the claim.

At $R=4/3$ the root is exactly $2$. For larger ratios the formula
gives an exponent below one half and does not close the half-power
comparison in general. No Lean verification is claimed.
