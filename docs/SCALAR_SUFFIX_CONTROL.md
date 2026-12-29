# A power improvement of the scalar tail bound under (H) alone

## Scalar statement

Let $0<a_-\le a(t,x)\le a_+$ satisfy (H), with no further
restriction on either variable. Write $R=a_+/a_-$ and
$$
 \alpha_*=(R+\sqrt{R(R-1)})^{-1}.
$$
For each $0<\alpha<\alpha_*$, each fixed $a_*>0$ and small $t$,
on either outward ray the scalar price law satisfies
$$
 Q_t(l)\le C_\alpha\,t(1+l)^{-\alpha}q_t(l),\qquad l\ge a_* . \tag{1}
$$
The constant can depend on $a_*$. No assertion of optimality is
made. The only previous scalar input beyond Gaussian bounds is
the fixed-distance estimate of [linear excess](LINEAR_EXCESS.md).

## 1. Conditional control on all terminal intervals

Work in outward coordinates, starting at zero, with drift bounded
by $B$ and volatility $\sqrt a$. Fix $l\ge1$ and condition on
$X_t\ge l$. Under the conditioned law write
$dX=b\,ds+\sqrt a(dW+h\,ds)$ as in
[conditioned drift comparison](APPROXIMATE_PERIODIC_TARGET.md).
For remaining duration $u$ put
$$
 H(u)=\int_{t-u}^t h^2\,ds,\quad
 V(u)=\int_{t-u}^t |h|\,ds,\quad d(u)=(l-X_{t-u})_+ .
$$
Here $V$ is a scalar control length, unrelated to the LSV multiplier.
If $M_s=\int_0^s h\,dW$, the conditional density martingale gives
$$
 \tfrac12 H(u)+M_t-M_{t-u}
 =-\log\Pr(X_t\ge l\mid X_{t-u}) . \tag{2}
$$
The probability on the right is for the original transition.
The identity follows by taking the terminal log density minus
its earlier value. It suffices to use rational durations and
then extend the inequalities below by continuity.

For any $\epsilon>0$ the right side is bounded by
$$
 (1+\epsilon)d(u)^2/(2a_-u)+C_\epsilon .
$$
Indeed the unconditioned martingale over the remaining interval
is a time-changed Brownian motion at a clock in $[a_-u,a_+u]$.
Require its Brownian value at $a_-u$ to exceed
$d(u)+Bu+2\sqrt{a_+u}$ and its subsequent minimum increment up to
$a_+u$ to exceed $-\sqrt{a_+u}$. Independence and a Gaussian
lower tail bound give the claim uniformly, including $d(u)=0$.

With conditional probability at least $1/2$ the following estimates
hold simultaneously for all $0<u\le t$, with
$J=1+\log(2+l^2/t)$:
$$
 H(u)\le (1+\epsilon)d(u)^2/(a_-u)+C_\epsilon J,
 \qquad |X_t-X_{t-u}-\int_{t-u}^t\sqrt a\,h\,ds|
 \le C_\epsilon\sqrt{uJ}
 \quad(t l^{-\alpha}\le u\le t). \tag{3}
$$
The first estimate applies also below the stated lower cutoff.
Here are probability details. By (2) at $u=t$ and the stopped
density argument in the linked note, $E H(t)\le C(1+l^2/t)$.
Discard probability at most $1/10$ to bound this clock by
$N=C'(1+l^2/t)$. On Brownian clock $[0,N]$ the martingale $M$
has, except with probability $1/10$, increments bounded by
$\epsilon'|v-w|+C_{\epsilon'}\log(2+N)$ at any clock pair $v,w$.
Indeed from each integer start use the exponential martingale bound
for both signs against a linear boundary of slope $\epsilon'$,
then take a union bound and round the earlier endpoint down
(the distance to the integer is at most one). Extend the Brownian
motion if the clock stops. Insert this in (2) with sufficiently
small $\epsilon'$ and a smaller preliminary tolerance.
For the price martingale under the conditioned law, on each dyadic
terminal interval of length $u_j=t2^{-j}$ use the maximal bound
from its left endpoint to control all increments to time $t$ by
$C\sqrt{u_j J}$. The $O(1+\log l)$ intervals down to the cutoff
cost together at most $1/10$ for large enough $C$. Absorb the
bounded drift. Finally discard overshoots $X_t-l>1$ at cost at
most $Ce^{-c/t}$ by the first-passage contraction in
[integrated shell comparison](INTEGRATED_SHELL_CLOCK.md).

## 2. A deterministic reverse estimate

On this good event, since $X_t\ge l$, (3) gives
$d(u)\le\sqrt{a_+}V(u)+C\sqrt{uJ}$.
Thus for any fixed $R_1>R$, choosing tolerances small enough,
$$
 uH(u)\le R_1 V(u)^2+C uJ,\qquad V(t)\ge c l .
$$
The last inequality follows from the terminal displacement and
$\sqrt{tJ}/l\to0$ uniformly for $l\ge1$ as $t\downarrow0$.

Choose $R_2>R_1>R$ so close to $R$ that
$\beta=R_2+\sqrt{R_2(R_2-1)}<1/\alpha$.
On the connected interval reaching $t$ where
$V(u)^2\ge C uJ/(R_2-R_1)$, set
$E=uH/V^2$, $w=uV'/V$. Then $1\le E\le R_2$ by Cauchy-Schwarz
and the preceding estimate, and almost everywhere
$$
 \frac{d\log E}{d\log u}=1+w^2/E-2w
 \ge 1+w^2/R_2-2w
 \ge (2\beta/R_2-2)(w-\beta).
$$
The last line uses the tangent at the larger root. Integrating
from $u$ to $t$ and using $\log E(t)-\log E(u)\le\log R_2$ gives
$$
 V(u)\ge c' l(u/t)^\beta .
$$
This interval extends down to $u_0=t l^{-\alpha}$: throughout
$[u_0,t]$ the squared lower bound divided by $uJ$ is at least
$c''l^{2-\alpha(2\beta-1)}/(tJ)$, uniformly divergent for small
$t$. Hence no first contact with the cutoff is possible.

Since $V(u_0)^2\le u_0 H(u_0)$, (3) now forces
$d(u_0)\ge c''' l^{1-\alpha\beta}$ for sufficiently small $t$.
In particular for all sufficiently large $l$,
$$
 \Pr(X_{t-u_0}\le l-1\mid X_t\ge l)\ge1/2 .
$$
The argument does not require the control to have a fixed sign.

## 3. Tail transfer and entropy consequence

On the last event the path hits $l-1$ during the final interval.
Under the original law restrict to starts of that interval below
or at $l-1$, and mix over the next hit. Each remaining transition
has tail at distance one bounded by $C u_0$ times its density
there by linear excess. Their density contribution is bounded by
the full density at $l$ (Gaussian domination justifies the hit
mixture near $l$). Since these paths give at least half the tail,
this proves (1) at large $l$. Linear excess covers bounded ranges.

Under the additional joint hypotheses of
[the entropy barrier](ENTROPY_WINDOW_BARRIER.md), with ordinary
uniform first Wasserstein Lipschitz continuity of reference factor
sections, this improves the necessary entropy exponent to every
$$
 \gamma=1+\frac{2}{3(1-\alpha)},\qquad 0<\alpha<\alpha_* .
$$
Indeed in section 3 of [local patches](LOCAL_TARGET_PATCHES.md)
use $d_L=L^\alpha$ by (1). For a fixed peak height the fraction
of exceptional slab dates on a shell is at most
$C s(L^{1-2\alpha}+L^{3-3\alpha})$.
Sum up to $\delta s^{-1/[3(1-\alpha)]}$ and choose $\delta$ small
as in the entropy barrier. The same backward invariant region
proof gives $E_{\rm entropy}(t)\le\exp(-c t^{-\gamma})$
for a nonzero difference. Thus a logarithmic production coefficient
strictly below $1+2/[3(1-\alpha_*)]$ suffices for trajectory
uniqueness, interpreting this threshold as infinite when $R=1$.
This consequence retains the joint ordering, transport, bounded
ellipticity, score and strip hypotheses. The scalar estimate alone
does not settle nonlinear uniqueness. No Lean verification is claimed.

[Freezing the terminal metric](TERMINAL_METRIC_FREEZING.md) improves the exponent at typical dates under a shape modulus.
