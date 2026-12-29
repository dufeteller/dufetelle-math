# Localizing price doubling to the terminal annulus

Let $a$ be bounded measurable, uniformly elliptic and uniformly
Lipschitz in space. Fix the price start $x_0$. Assume there are
$\theta,\delta\in(0,1/2)$ and $K<\infty$ such that for each
terminal pair $(t,z)$ with $d=|z-x_0|\ge K\sqrt t$ the restriction to
$$
 [(1-\delta)t,t]\times[z-\theta d,z+\theta d]
$$
has the form $k(s)\sigma(s,x)^2$ with $k,\sigma$ uniformly positive
and bounded, and $\sigma$ of uniformly bounded time variation in
the spatial supremum norm on **this rectangle only**. The
factorization can change with the rectangle. Spatial Lipschitz
control of $\sigma$ follows from that of $a$.
Then the price doubling hypothesis of
[median entrance](MEDIAN_WINDOW_ENTRANCE.md) holds.

## 1. Global Gaussian controls

By scalar identification work with the scalar SDE. Section 1 of
[excursion doubling](EXCURSION_PRICE_DOUBLING.md) gives the Gaussian
upper bound for every transition, and the near-diagonal lower
bound. Chaining gives for all endpoints a lower bound
$$
 q(t,v)\ge c t^{-1/2}\exp(-C|v-x_0|^2/t).
$$
Indeed choose the number of equal subintervals comparable to
$1+|v-x_0|^2/t$ with a large fixed prefactor ensuring all time
steps are short. The intermediate intervals of radius one eighth
of the step's square root cost a fixed factor at each step.
The same constants apply to any extension with the same coefficient
bounds. All density bounds are understood almost everywhere.

## 2. Replace only the final segment

Put $R=d/\sqrt t$. For any fixed $c_0$ it suffices to handle large
$R$, since bounded $R$ follows from Section 1. Write
$J=[z-c_0\sqrt t/R,z+c_0\sqrt t/R]$ and
$I=[z-\theta d,z+\theta d]$. For large $R$ the distance from
$J$ to either boundary of $I$ is at least $\theta d/2$.

Fix $0<\epsilon<\delta$ and $s=(1-\epsilon)t$.
Extend the coefficient on $[s,t]\times I$ by clamping the space
argument to $I$. This preserves the local variation and spatial
Lipschitz bounds. Evolve the *same* earlier law at $s$ using this
extension. Denote the terminal density by $\widetilde q$.
For starting states in the interior of $I$, the original and
extended processes agree until first exit by pathwise uniqueness.
Their terminal submeasures from paths staying inside are identical.
For starts outside, paths ending in $J$ must hit the boundary.
Thus in either process the remainder on $J$ is a mixture of
transitions from the boundary over durations $0<u\le\epsilon t$,
with mixing mass at most one by first hitting and the strong
Markov property. By the Gaussian upper bound its density is at most
$$
 C\sup_{0<u\le\epsilon t}u^{-1/2}
      \exp(-c\theta^2d^2/u)
 \le C't^{-1/2}\exp(-c'\theta^2R^2/\epsilon).
$$
The last inequality uses $R\ge1$ and absorbs the inverse square
root in half the exponent. These bounds on mixtures can equivalently
be applied to every Borel subset of $J$ before taking densities.

Choose $\epsilon$ sufficiently small that this upper bound is less
than one quarter of the original lower bound on $J$ for all large
$R$. Hence the common surviving submeasure has density at least
$3q/4$ there. In particular $\widetilde q$ is comparable to $q$.
For the next step retain only the extended mixture from starting
points in $I$ at $s$ (including its exiting paths). Its density
also lies between $3q/4$ and $5q/4$ on $J$.

## 3. Uniform comparison within the retained mixture

For each such start $w$, $|w-z|\le\theta d$. The price comparison
in [bounded variation doubling](BV_TIME_PRICE_DOUBLING.md) applies
to the extended transition over $\epsilon t$, uniformly in $w$.
Its comparison radius is a fixed multiple of
$$
 \frac{\sqrt{\epsilon t}}{1+|w-z|/\sqrt{\epsilon t}}
 \ge \frac{\epsilon}{\sqrt\epsilon+\theta}\frac{\sqrt t}{R}.
$$
Choose the fixed radius multiple accordingly. Equivalently use the
mass doubling conclusion of that proof for each concentric pair
of intervals in $J$ centered at $z$, which avoids any choice of
pointwise density versions in the mixture. Integrating and using
the preceding mass comparison gives doubling for the original
law. No restriction on the earlier history of the target is used
beyond its global ellipticity and spatial Lipschitz bounds.

## 4. A class with infinite global time variation

For $x_0=0$, take a smooth bump $\psi$ supported in $[-1,1]$
with $\psi(0)=1$, fix $0<\lambda<1/2$, and choose disjoint time
intervals $I_n\subset[T/2,T]$ accumulating at $T$. Set
$$
 a(t,x)=1+\lambda\sum_{n\ge1}1_{I_n}(t)\psi(x-10^n),
 \qquad 0\le\psi\le1 .
$$
For $\theta=1/4$ each terminal spatial annulus intersects at most
one bump, so its shape has uniformly bounded time variation.
The global variation in spatial supremum norm is infinite. Even
factoring out a bounded positive scalar with bounded positive
remaining shape cannot repair this, since division by the value
at zero would recover $a$ from that shape and preserve finite
variation. This example varies in the wings themselves.

The result is still conditional on annular regularity and does
not settle arbitrary time-measurable spatial shapes. It supplies
only the scalar input, not the two local estimates on the joint
reference law. No Lean verification is claimed.
