# Arbitrary time oscillations of the price target inside a diffusive band

Here is a class outside the bounded-variation argument.
Let $a$ be bounded measurable, $\lambda\le a\le\Lambda$, $\lambda>0$,
uniformly Lipschitz in space. Assume for some $K>0$
$$
 a(t,x)=a_\pm(t)\quad\text{if }\ \pm(x-x_0)\ge K\sqrt t .
$$
The two exterior values and the interior spatial shape need no time
regularity. Then the scalar price density at each $0<t\le T$ is
comparable on intervals of radius $c\sqrt t/(1+|x-x_0|/\sqrt t)$
for each fixed $c$. This supplies the doubling hypothesis of
[median entrance](MEDIAN_WINDOW_ENTRANCE.md). By scalar identification
it suffices to use the scalar SDE with drift $-a/2$ and variance $a$.

## 1. Central estimates without time derivatives

For clarity here is a direct short-time kernel argument. Let
$G(s,x;t,y)$ be the Gaussian density at $y-x$ of variance
$\int_s^t a(u,y)du$ and zero drift. Put
$$
 H(s,x;t,y)=(a(s,x)-a(s,y))G_{xx}/2-a(s,x)G_x/2 .
$$
For a centered Gaussian kernel $g_{C(t-s)}(y-x)$ of sufficiently
large variance, direct differentiation and the Lipschitz bound give
$|G|\le C_0 g_{C(t-s)}$ and
$|H|\le C_0(t-s)^{-1/2}g_{C(t-s)}$.
Itô applied to $G$ integrated against a smooth compact terminal test
gives $P=G+P*H$ for the transition measure and time-space convolution.
Indeed stop before $t$, then the Gaussian with terminal spatial
freezing converges to the identity: replacing $a(u,y)$ by $a(u,x)$
in the integrated kernel costs $O(\sqrt{t-s})$ in absolute integral
by the Gaussian variance derivative bound and spatial Lipschitzness.
Time derivatives are needed only almost everywhere for the absolutely
continuous integrated variance. The integrable bound on $H$ passes
the terminal limit.

Iteration gives $P=\sum_{n\ge0}G*H^{*n}$. The absolute bound on
term $n$ is
$$
 C_0 g_{C(t-s)}(y-x)
 (C_0\sqrt\pi)^n(t-s)^{n/2}/\Gamma(1+n/2)
$$
by Gaussian convolution and the simplex beta integral. The same
scalar factor without $C_0g$ bounds the total variation remainder
$P*H^{*n}$ since $P$ is a probability kernel, proving convergence.
Thus there is a Gaussian upper bound, and for $|y-x|\le\sqrt{t-s}$
the leading Gaussian dominates the error for sufficiently short
times, giving a lower bound $c_0/\sqrt{t-s}$.
For any fixed $M$ chain a fixed number $n$ of equal subintervals
with $T/n$ small and $M/\sqrt n\le1/2$. Integrate intermediate
states within $\sqrt{t/n}/8$ of linear interpolation to obtain
$p(0,x_0;t,y)\ge c_{M,T}/\sqrt t$ for $|y-x_0|\le M\sqrt t$.
All comparisons can be read almost everywhere in the terminal variable.

## 2. An exterior excursion representation

Fix the terminal time and reflect the left side if needed. In the
outward coordinate $z=\pm(x-x_0)$ set $b=K\sqrt t$ and $d=b+\sqrt t$.
Until the terminal date, whenever $z\ge b$ the variance is the
deterministic exterior value. Start counting hits of $d$, requiring
a return to $b$ between successive hits. Write $\nu$ for the sum
of the hitting time laws restricted to $[0,t)$.

Its mass is bounded uniformly. Indeed from each hit there is a
fixed positive probability of no return before $t$: a Brownian
motion with drift $\mu=\mp1/2$ in variance time stays above
$-\sqrt t$ up to clock length $\Lambda t$ with probability bounded
below by scaling and $t\le T$. Conditional iteration gives a geometric
bound. Also $\nu([0,t/2])\ge c>0$ since the scalar central lower
bound at time $t/2$ gives positive uniform probability of being
beyond $d$ by that date.

For $z>d$ the terminal density is the sum over hits followed by
no return. By the strong Markov property and the killed Brownian
kernel (reflection after removing constant drift), it equals
$$
 \int_{[0,t)} e^{\mu(z-d)-\mu^2 v/2}
 g_v(z-d)\left[1-e^{-2(z-b)(d-b)/v}\right]\,\nu(ds),
 \qquad v=\int_s^t a_\pm(u)du .
$$
Every path ending beyond $d$ has such a final crossing. The geometric
bound excludes infinitely many crossings almost surely.

## 3. Discard very late hits uniformly

Take $z\ge d+\sqrt t$, $L=(z-d)/\sqrt t\ge1$. The bracket lies
between $1-e^{-4/\Lambda}$ and one. After removing the common
factor $e^{\mu(z-d)}$, the part from $s\le t/2$ is at least
$c t^{-1/2}e^{-L^2/\lambda}$ since $\lambda t/2\le v\le\Lambda t$.
The part from $s>(1-\epsilon)t$ is at most
$C t^{-1/2}e^{-L^2/(4\Lambda\epsilon)}$ by the uniform mass bound
and the Gaussian formula (absorb the inverse square root into
half the exponent using $L\ge1$). Choose a fixed sufficiently small
$\epsilon$ to make the latter at most half the former for every $L$.

On the retained times $v\ge\lambda\epsilon t$. Changing $z$ within
the stated price radius changes the Gaussian exponent by a bounded
amount and the drift exponential by a bounded factor. The bracket
remains uniformly comparable whenever both points are beyond
$d+\sqrt t$. Integrate against the same $\nu$ and restore the
discarded part. Intervals intersecting the central region are handled
by Section 1 with a fixed enlarged $M$. This proves the claim.

For example take
$a(t,x)=1+\epsilon\min(1,\sqrt t)\,h(t)\psi((x-x_0)/\sqrt t)$
with smooth compactly supported nonzero $\psi$, bounded measurable
$h$ and sufficiently small $\epsilon$. Spatial Lipschitz constants
are uniform even for arbitrarily rapid time oscillation. If $h$
alternates between zero and one infinitely often near a positive
date, the shape need not have bounded time variation, even after
factoring out a scalar (compare an interior price to an exterior
one).

This is an alternative target class. It does not establish doubling
for arbitrary spatial shapes measurable in time, nor remove the
two local averaged hypotheses on the reference law. No Lean
verification is claimed.
