# Dyadic conditioning at a moving distance

Fix a polynomial window $a_*\le l\le t^{-M}$, $M>0$.
Under (H), take the spatial profiles of
[early crossing](EARLY_CROSSING_ENDPOINT.md), uniformly positive,
bounded and spatially Lipschitz. For any $\epsilon>0$ assume
$$
 \sup_{u\le t,x}\left|\int_{t-u}^t(a(r,x)/m_t(x)-1)\,dr\right|
 \le C t^{1+(1+\epsilon)M}. \tag{1}
$$
Then $Q_t(l)\le C_M t q_t(l)/(1+l)$ throughout the window.
The earlier sufficient power was $1+3M$. Only one coordinate
is used for all the subintervals ending at $t$.

## 1. Relative clock precision on each suffix

Work in outward coordinates with $z(x)=\int_0^x m_t^{-1/2}$,
$Z=z(l)$ and $c l\le Z\le C l$. Consider large $l$, put
$u_j=t2^{-j}$ and use durations $u=u_j\ge t/l$.
Set $S_u=u l^2/t^2$, $\delta=l^{-\nu}$ where
$0<\nu<\min(\epsilon/4,1/4)$.
For a transition started anywhere at $t-u$, denote its elapsed
variance clock in this coordinate by $A_r$, $0\le r\le u$.
For any fixed $K$ and all sufficiently large $l$,
$$
 \Pr\left(\sup_{r\le u}|A_r-r|>\delta u\right)
 \le 2e^{-K S_u}. \tag{2}
$$
Indeed the primitive from $t-u$ is bounded by $C t/l^{1+\epsilon}$
by subtraction. Mollify in space at radius $\delta^2$.
The primitive and its first two spatial derivatives are bounded by
$C t l^{-1-\epsilon}\delta^{-2i}$, $i=0,1,2$.
The Itô argument of early crossing costs at most
$$
 C\left(u\delta^2+t l^{-1-\epsilon}
       +ut l^{-1-\epsilon}\delta^{-4}\right)=o(\delta u)
$$
deterministically. The martingale bracket is at most
$C u t^2 l^{-2-2\epsilon}\delta^{-4}$. The maximal exponent
is therefore at least $c S_u l^{2\epsilon}\delta^6$,
which dominates $K S_u$. The estimates are uniform over all
the indicated suffixes and starting prices.

## 2. Conditional midpoint estimate

Write $d=Z-z(X_{t-u})$ for the signed starting gap and assume
$$
 \tfrac12 Z u/t\le d\le 2Z u/t .
$$
Let $p$ be the probability of finishing at or above the threshold
from this starting state. The coordinate process is a Brownian
motion at clock $A$ plus a drift of magnitude bounded by $B_0$.
Requiring the Brownian value at $(1-\delta)u$ to be between
$d+B_0u+2\sqrt u$ and $d+B_0u+3\sqrt u$, and its increments thereafter
through $(1+\delta)u$ to stay above $-\sqrt u$, gives
$$
 p\ge c_1\exp(-d^2/(2u)-C_1\delta S_u).
$$
Subtract (2) from the Brownian event probability, choosing $K$
large compared with the fixed upper bound for $d^2/(u S_u)$.
Here $S_u\ge l/t$, so the $O(\sqrt{S_u}+1)$ exponent error is
absorbed by $\delta S_u$. No independence from the random clock
is used.

Let $\zeta=\delta^{1/8}$ and $d'=Z-z(X_{t-u/2})$.
We claim that conditional on the terminal tail,
$$
 \Pr(|d'-d/2|>\zeta d\mid X_t\ge l,X_{t-u})
 \le C_2\exp(-c_2\zeta^2 S_u). \tag{3}
$$
Here probabilities are for the transition from the given state.
To verify it, extend the clock Brownian motion if needed.
Except for (2) and Brownian oscillations of probability at most
$C\exp(-c\zeta^2 S_u/\delta)$, the two coordinate increments
from the starting point at elapsed times $u/2,u$ differ from
$B_{u/2},B_u$ by at most $\zeta d/8$. Indeed apply the two-sided
Brownian maximal estimate on the deterministic windows of radius
$\delta u$ about these dates and use $B_0u=o(\zeta d)$.

At time $u$ sharpen the tolerance to $\delta^{3/8}d$.
The additional exceptional probability is at most
$C\exp(-c\delta^{-1/4}S_u)$ by the same maximal estimate.
Both exceptional probabilities remain negligible
after division by $p$, and $\delta^{3/8}=o(\zeta^2)$.
On the remaining event $B_u\ge (1-\delta^{3/8})d$.
The subevent $B_u>(1+\zeta/2)d$ costs at most
$\exp(-(1+\zeta/2)^2d^2/(2u))$. Otherwise a bad midpoint forces
$|B_{u/2}-B_u/2|\ge \zeta d/2$.
This centered bridge variable is independent of $B_u$ with
variance $u/4$. Multiply its Gaussian tail by the probability
of the preceding lower bound on $B_u$ and divide by $p$.
Since $d^2/u\asymp S_u$ and $\delta+\delta^{3/8}=o(\zeta^2)$,
this proves (3) with $\zeta=\delta^{1/8}$.

## 3. Iteration and density transfer

Stop at the last dyadic duration $u_j\ge A t/l$, with $A$
a sufficiently large fixed constant. The initial gap is $Z$.
Each successful midpoint step multiplies the normalized gap
$d/(Zu/t)$ by a factor in $[1-2\zeta,1+2\zeta]$.
There are at most $1+\log_2 l$ steps, so the normalized gap
stays in $[1/2,2]$ for all sufficiently large $l$.
By the scalar Markov property under terminal conditioning, (3)
applies at each step on histories with no previous failure.
The total conditional failure probability is at most
$C(1+\log l)\exp(-c\zeta^2 l/t)<1/2$.
On success the last gap is at least $cA/2$, so in original
coordinates the price is below $l-1$ by choosing $A$ large.
The first-hit mixture on this final interval of duration at most
$2At/l$ proves the assertion. Fixed bounded displacements away
from zero use the original fixed-distance estimate.

For $a(s,x)=2+\sin x\sin(s^{-p})$ with $p>0$, the signed
primitive estimate in early crossing thus gives the unit power
on every window with $M<p$. This does not by itself guarantee
a sufficiently large window for the joint entropy proof.
The other joint hypotheses remain unchanged. No Lean check
is claimed.
