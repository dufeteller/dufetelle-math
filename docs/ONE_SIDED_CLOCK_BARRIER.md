# One-sided conditional barriers for the price clock

Assume (H) and the uniform spatial profile bounds of
[dyadic conditioning](DYADIC_CONDITIONAL_CLOCK.md).
Write $P(t)$ for the supremum of the absolute signed primitive
in (1) there, without imposing a rate. For sufficiently large $l$
on either ray put
$$
 n=1+\log l,\qquad
 D=\min\{l,\ c t/(P(t)n^4)\},
$$
with the second term infinite for zero primitive and $c>0$
a sufficiently small structural constant. Then
$$
 Q_t(l)\le C\frac{t}{1+D}q_t(l). \tag{1}
$$
In particular $P(t)=O(t^{1+p})$ with $p>0$ suffices for every
power below $1/2$ on $1\le l\le t^{-2p}$, and for power one
on $1\le l\le t^{-p}/(1+|\log t|)^4$. This does not claim
power one on the full critical window.

## 1. A single transition at the lower barrier

For clarity use $N=1+\log D$ instead of $n$ in setting the local
tolerances. Bounded $D$ is covered by the fixed-distance estimate.
Let $u\in[t/D,t]$ and start at time $t-u$ at transformed signed
gap $d=z(l)-z(X_{t-u})$ with
$c_0Du/t\le d\le C_0Du/t$ for fixed positive constants.
The coordinate $z$ is the same on the entire horizon.
Set $S=uD^2/t^2$, $\zeta=\zeta_0/N$ and
$\delta=c_1\zeta^2$ with small fixed $\zeta_0,c_1$.
In particular $S\ge D/t$. Let $M_r$ be the martingale part of
the transformed displacement and $A_r$ its bracket since this start.

For a chosen large structural $K$, uniformly over these starts,
$$
 \Pr(\sup_{r\le u}|A_r-r|>\delta u)\le 2e^{-K S}. \tag{2}
$$
Indeed $P(t)\le c t/(D N^4)$ since $D\le l$.
In the primitive Itô estimate of dyadic conditioning use spatial
radius $c_2\delta$, with $c_2$ small to absorb the mollification
error. The deterministic terms besides this error are bounded by
$C P(t)(1+u/\delta^2)$, which is at most $\delta u/2$
for sufficiently small $c$ since $u\ge t/D$ and
$P(t)/\delta^3\le C c t N^2/D$.
The martingale bracket is at most $C u P(t)^2/\delta^2$,
so the maximal exponent is at least
$c_3u\delta^4/P(t)^2\ge K S$ by decreasing $c$ further.
All constants here may depend on the fixed tolerances.

As in dyadic conditioning the terminal tail probability from this
state is at least
$$
 c_4\exp(-d^2/(2u)-C_4\delta S).
$$
The clock Brownian event gives this after subtracting (2):
$\sqrt S=o(\delta S)$ for large $D$, and $K$ is taken larger
than the structural base exponent.

## 2. A sharper midpoint upper bound

Consider terminal success and a midpoint gap below
$(1/2-\zeta)d$. If $B$ bounds the transformed drift, these imply
$M_u\ge d-Bu$ and $M_{u/2}\ge(1/2+\zeta)d-Bu$.
On the good clock event the two half brackets are each at most
$u(1/2+2\delta)$. Use the exponential martingale with deterministic
tilts $(1+2\zeta)d/u$ and $(1-2\zeta)d/u$ on the two halves.
The stochastic integral is bounded below on this event by
$$
 (1-2\zeta)(d/u)(d-Bu)+4\zeta(d/u)((1/2+\zeta)d-Bu)
 \ge (1+4\zeta^2)d^2/u-Cd .
$$
Half its bracket is at most
$(1+4\zeta^2)(1/2+2\delta)d^2/u$.
Thus, adding the exceptional probability and dividing by the
terminal lower bound, conditional failure costs at most
$C_5\exp(-c_5\zeta^2 S)$. Choose $c_1$ sufficiently small after
$c_0,C_0$ to absorb the terms in $\delta S$, and use
$d/S\le C t/D=o(\zeta^2)$. This avoids replacing the clock
Brownian motion by deterministic-time values pathwise.

## 3. Order removes the upper gap requirement

For the scalar diffusion the transition from start to midpoint
is totally positive of order two by the two-path meeting argument.
Multiplying its terminal variable by the positive probability of
success from midpoint to maturity and normalizing each starting
row preserves this property. In particular, given terminal success,
the midpoint law is stochastically increasing in starting price.
Indeed integrate the two-by-two determinant over midpoint pairs
on opposite sides of a threshold. The increasing spatial coordinate
does not change the order.

At duration $u_j=t2^{-j}$ prescribe the lower gap
$d_j=c_* D 2^{-j}(1-2\zeta)^j$ with $c_*$ below the uniform
lower bound for $z(l)/l$. Until the last dyadic duration at least
$At/D$ these gaps lie in the range of section 1 with constants
independent of $D$: the number of steps is at most $\log_2 D$
and $(1-2\zeta)^j$ is bounded below by a positive constant.
Fix $\zeta_0$ first, then the range constants and the other
tolerances. At each step with actual gap at least $d_j$, the
conditional probability of falling below $d_{j+1}$ is at most
that from the exact barrier start. Thus section 2 and the Markov
property bound the total conditional failure probability by
$C N\exp(-c D/(tN^2))<1/2$ for large $D$.
No estimate on the actual upper gap is needed.

At the last duration the prescribed gap exceeds the coordinate
length of one physical price unit by choosing $A$ large.
The first-hit mixture on the remaining interval of length at
most $2At/D$ gives (1).

## 4. Consequence for the joint comparison

On $l\le t^{-2p}$ one has $D\ge c'\sqrt l/(1+\log l)^4$ for
large $l$ under the stated power bound on $P$. Hence any exponent
strictly below $1/2$ is available. The same conclusion holds on
any fixed constant multiple of the window. In particular if the
nonzero entropy bound is $Y(t)=O(t^{-P_0})$ with $P_0\le1+4p$,
the active radii $\sqrt{tY}$ are covered. In the polynomial
localization of [terminal integral contrast](TERMINAL_INTEGRAL_CONTRAST.md)
one may take sufficiently large constant multiples of the active
upper radius for Gaussian tail integration: the larger Gaussian
exponent dominates the lower bound on the smaller window.
Choose the exponent sufficiently near one half as in
[sublinear bands](SUBLINEAR_BAND_CONTRAST.md). Under the remaining
autonomous bounded elliptic comparison and score assumptions this
gives one-time equality and subsequently trajectory equality.
Neither the primitive rate nor the background inputs are established
under (H), (L), (C) alone. This proof is not Lean verified.
