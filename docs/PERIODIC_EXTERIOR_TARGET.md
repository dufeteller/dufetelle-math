# Exterior periodic targets with measurable time dependence

## Result

In [polynomial price windows](POLYNOMIAL_PRICE_WINDOWS.md), section 2,
replace its extra scalar hazard bound by the following assumption.
On each exterior ray the target is spatially periodic with a fixed
positive period, possibly different on the two rays. The periodic
profile may change measurably with time. On the bounded middle
interval retain (H) alone. Then the same conditional uniqueness
conclusion holds with ordinary uniform first Wasserstein Lipschitz
continuity of the reference factor sections, with no smallness
requirement on the logarithmic production coefficient.

The remaining assumptions of that comparison are unchanged, including
the bounded elliptic joint point setting, strict correlation gap,
bounded drift, monotone Lipschitz representation in a bounded Lipschitz
profile, strip comparison, score and trace hypotheses.
For instance $a(t,x)=2+\sin(x-\omega(t))$ for any measurable
$\omega$ meets the target test. This checks only the target.

The new step is purely scalar. We prove on both outward rays for
each $a_*>0$ and small $t$ that
$$
 Q_t(l)\le C_{a_*}\frac{t}{1+l}\,q_t(l),\qquad l\ge a_* . \tag{1}
$$
Here $Q$ and $q$ are the outward tail and density of the scalar
diffusion. Its drift on the ray is a fixed signed half of its variance.

## 1. Order of killed tails one period apart

Fix an outward boundary $b>0$ beyond which the period is $P>0$.
Start at $d=b+1$ at any date and kill upon reaching $b$. Denote
the surviving subprobability tail after duration $u$ by $S_u(l)$,
suppressing the starting date. All estimates are uniform in that date
within the small-time interval. We claim
$$
 S_u(l-P)/S_u(l)\quad\text{is nondecreasing in }l
 \quad(l>b+P). \tag{2}
$$

To see this extend the periodic profile to the whole line in the
outward coordinate, preserving the ellipticity and Lipschitz bounds.
For the unrestricted diffusion each transition kernel preserves
likelihood ratio order. Indeed for starting points $x_1<x_2$ and
ordered terminal sets $A<B$, the probability of the two independent
paths ending in $A,B$ respectively is at least the probability of
ending in $B,A$. The reversed order requires a meeting. From the
first meeting the two continuations are exchangeable by the strong
Markov property, including the time coordinate. This proves the
two-by-two determinant inequality. Integrating it over ordered
starting pairs proves preservation for ordered input measures:
the difference of the two output products is the integral over
$x_1<x_2$ of the kernel determinant against the difference of the
two input products in that order. This difference is nonnegative
for initially ordered point masses or densities in likelihood ratio
order. The output density order follows by differentiation of
ordered intervals.

Now compare starts $d,d+P$ with killing boundaries $b,b+P$.
First impose killing only on a finite deterministic grid. After
each transition truncate the first density below $b$ and the
second below $b+P$. This preserves the order since the higher
cutoff only removes mass on the left of the second density.
The second surviving law is the translate of the first by $P$.
Likelihood ratio order implies order of tail ratios by applying
the determinant inequality to $[l_1,l_2)$ and $[l_2,\infty)$.
Pass through refining dyadic grids. Continuous paths hitting a
boundary strictly before the endpoint cross it immediately almost
surely by nondegeneracy and bounded drift (time change of the
martingale and Brownian oscillation at zero). Terminal boundary
atoms are absent. This proves (2) for continuous killing.

The tail at $d$ is bounded below by a uniform positive constant
for small $u$: use the free Gaussian lower kernel on a right
interval of length $\sqrt u$ and subtract the probability of
hitting $b$, exponentially small in $1/u$. Farther out,
$S_u(l)\le C\exp(-c(l-d)^2/u)$. Consequently, for large $l$,
$$
 S_u(l)\le e^{-c_1 l/u} S_u(l-P). \tag{3}
$$
Indeed take $n=\lceil(l-d)/P\rceil$. The product of $n$ successive
ratios from $l$ down to $l-nP$ is at least
$c\exp(c'(l-d)^2/u)$. Each ratio is bounded by the first by
(2), with the same tail-ratio argument valid at all thresholds
(the translated tail is constant below its boundary). Equivalently
one may take the floor and use a Gaussian lower bound at $d+P$
with a fixed exponential cost. The surviving tails are positive
by finitely many short interior transitions. Since $n=O(l)$,
(3) follows with a fixed constant.

## 2. A short final interval

For a large threshold $l$ set $m=l-1$ and split the duration $u$
into $s=u-\tau$ and $\tau=K u/l$, with $K$ a large fixed constant
and $l>2K$. The surviving terminal probability contributed by paths
at or above $m$ at time $s$ is at most $S_s(m)$.
The contribution from below $m$ is at least
$$
 c\exp(-C_P/\tau)\,[S_s(m-P)-S_s(m)].
$$
Indeed from $[m-P,m]$ the free Gaussian lower bound to $[l,l+1]$
gives this estimate after subtracting the probability of hitting
$b$, at most $C\exp(-c(m-P-b)^2/\tau)$. By (3), choosing $K$
so that $C_P/K<c_1/4$ and then taking $l$ large makes this
contribution at least $S_s(m)$. Thus it suffices to bound the
part arriving from below $m$.

Such paths hit $m$ during the final interval. Given this hit, let
$v\le\tau$ be the remaining duration. The free transition from $m$
has tail at $l$ at most $C v$ times its density at $l$ by the
fixed-distance estimate of [linear excess](LINEAR_EXCESS.md)
at distance one. This estimate is uniform under translations of
space and starting time. The killed transition has no greater tail,
and its density at $l$ is at least half the free density there
for all sufficiently large $l$. Indeed the removed density is
at most
$$
 \sup_{0<w\le v} C w^{-1/2}\exp(-c(l-b)^2/w)
$$
by the strong Markov property at the boundary, whereas the free
density is at least $c v^{-1/2}\exp(-C/v)$. Mix over the first
hit of $m$ in the final interval for the paths starting below $m$.
Their contribution to the density is bounded by the whole killed
density $p_u(l)$. The hit integral defines a continuous density
near $l$ by Gaussian domination at positive distance from $m$.
Together with the preceding comparison this proves
$$
 S_u(l)\le 2C\tau p_u(l)\le C' (u/l)p_u(l).
$$
All density statements may also be read at Lebesgue points.

## 3. Returning to the original target

Decompose into successive excursions beginning at hits of $d$
after returns to $b$, as in polynomial price windows. Start the
first at the first hit of $d$. Every terminal event beyond $l>d$
lies in one such excursion. Conditional on the start of each,
the killed estimate applies with remaining duration at most $t$.
Summing gives (1) at large thresholds. For a density justification,
the number of such starts has finite expectation at small times:
after each return the chance of crossing the unit gap by the
horizon is uniformly below one by the martingale maximal bound.
The kernels near $l$ are uniformly bounded by Gaussian bounds
away from $d$. On the remaining bounded ranges use linear excess.
The argument applies in either outward coordinate.

Applying the spatial variance estimate and entropy localization
of polynomial price windows gives equality of the joint laws at
each date and then of the trajectory laws. Periodicity is an extra
structural assumption, not a consequence of (H). The scalar proof
does not verify the joint transport and score hypotheses, and the
argument has not been checked in Lean.

[Approximate periodicity in value](APPROXIMATE_PERIODIC_TARGET.md) allows nonperiodic perturbations with no derivative approximation.
