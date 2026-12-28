# A moving price tail criterion

Keep the bounded elliptic setting, matched levels, positive-strip
assumptions, mixed trace and scaled density power input of
[Gaussian tilting](LOCAL_GAUSSIAN_TILT.md). Write $W=Z$ for
its pair test or $W=B$ for the reference form with the same small
Fisher allowance and fixed entropy constant. Replace the exponential
test on $W$ by the following two conditions.

1. For the reference mean $n$ assume the local estimate (2) of
   [local reference regularity](LOCAL_REFERENCE.md) on scaled
   intervals, just its norm bound for all $p\ge2$. For instance
   $t|n_x|^2\le C(1+|x-x_0|^2/t)$ suffices.
2. Let $W_t^*$ be the decreasing rearrangement under $q(t,x)dx$,
   and fix any $0<\beta<1/13$. Define
$$
 A(t)=\sup_{v\ge t^{-\beta}}
 \frac{e^v}{v}\int_0^{e^{-v}} W_t^*(u)\,du .
$$
   Assume local integrability away from zero and
$$
 \liminf_{s\downarrow0}\frac{\int_s^{t_*} A(t)\,dt/t}
 {\log(t_*/s)}<\frac{1}{13C_*}.
 \tag{1}
$$
Here $t_*$ is sufficiently small and $C_*$ is the coefficient of
the normalized score cost in the backward estimate below. One
can use zero lower limit to avoid knowing this constant.
The supremum is measurable by restricting to rational $v$ above
the cutoff, using continuity of the integral when finite.

Then the one-time laws and the trajectory laws agree.

## Proof

The first condition gives the spatial modulus used for tilting by
Hölder on an interval of length $h$ with $p=2+\log(1/h)$.
It gives the divergence drift estimate on the smaller cylinders
directly. Thus sections 1 through 4 of Gaussian tilting apply
without the exponential test. In particular if entropy is positive
at some date, fixed-strip comparison and the forward estimate give
$y=1+\log(1/E)\ge c t^{-1/13}$ for all sufficiently small times.

In either version the backward inequality before applying Jensen is
$$
 -y'\le C_*\int W\,d\mu/t+C/t+C b(t)(1+t^{1/4}y^{1/4}),
 \qquad d\mu=qH^2\,dx/E .
$$
Here $H^2$ is the squared Hellinger distance without the half,
$b$ is integrable, and in the reference version the Fisher term
has already been absorbed. Since $H^2\le2$ and $\int qH^2\le E$,
the density of this subprobability relative to price is bounded
by $2/E$. Integrating the layer bound
$\mu(W>r)\le\min(1,2q(W>r)/E)$ over $r$ yields
$$
 \int W\,d\mu\le e^v\int_0^{e^{-v}}W_t^*(u)\,du,
 \qquad v=\log(2/E)=y-1+\log 2 .
$$
For small times $t^{-\beta}\le v\le y$. Divide by $y$.
The additive errors are integrable since $1/(ty)\le C t^{1/13-1}$.
Thus for a sufficiently small fixed $\tau$,
$$
 \log y(s)\le C_\tau+C_*\int_s^\tau A(t)\,dt/t .
$$
The forward lower bound forces the lower logarithmic average in
(1) to be at least $1/(13C_*)$, a contradiction. Fixed-strip
identification and continuity then give equality on path space.

## Price envelopes

For example suppose $W\le g(t)+k(t)|x-x_0|^2/t$ with nonnegative
coefficients. The Gaussian price tail gives
$W_t^*(u)\le g(t)+C k(t)(1+\log(1/u))$, so
$A(t)\le t^\beta g(t)+C'k(t)$.
One may take $g(t)=t^{-\gamma}$ for $0<\gamma<\beta$ and
$k(t)=j$ on $j^2\le\log(1/t)<j^2+1/j$ for integers $j\ge2$,
zero elsewhere. The logarithmic integral of $k$ up to length
$N$ is $O(\sqrt N)$. This permits both a diverging additive
allowance and arbitrarily large intermittent quadratic coefficients.
The envelope is illustrative, not a construction of a solution.
The separate mean regularity condition still applies. In particular
this argument does not give uniqueness under (H), (L), (C) alone.
This is an analytical proof without Lean verification.

[Dispersion weighting](DISPERSION_WEIGHTED_TAIL.md) uses the joint score with a multiplier-dependent cost.
