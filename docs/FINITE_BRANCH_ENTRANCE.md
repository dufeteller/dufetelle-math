# Finite inverse branches with no symmetry or common starting root

Use the bounded elliptic SDE, spatial price doubling and integrated
Fisher assumptions of [time-window entrance](TIME_WINDOW_FISHER_ENTRANCE.md).
Suppose $V(t,x,y)=v(t,x,F(t,x,y))$, with $v$ uniformly Hölder in
its last variable, and the following conditions.

* $F$ and finitely many maps $b_j(t,x,u)$ are uniformly Lipschitz
in the two spatial arguments and uniformly $1/2$-Hölder in time.
For every $(t,x,y)$ at least one $j$ satisfies
$b_j(t,x,F(t,x,y))=y$. The other maps need not take values in
the exact level set. No separation or ordering of the branches
is required.
* In the [median-window test](MEDIAN_WINDOW_ENTRANCE.md) replace
the variance by $\operatorname{Var}(F(s,l,Y_s)\mid X_s=l)$.

Then the original signed joint path laws agree on the full horizon.
The feature $F$ may be unbounded while $V$ remains bounded above
and below. This avoids imposing a globally Lipschitz inverse of a
bounded multiplier on an unbounded state space.

## 1. Absolute conditional moments without a conditional variance test

Write $R=(1+|x-x_0|^2/t)^{1/2}$ and $Z=(y-y_0)/\sqrt t$.
The dyadic reconstruction before its moment step yields uniform
scaled $L^4$ norms and $L^1$ continuity of conditional densities
with exponent $\nu=19/100$ for price displacements scaled by
$\sqrt t$. These conclusions do not use any variance assumption.

For every $0<h\le1$ the price mass of the interval of radius
$h\sqrt t$ around $x$ is at least $c e^{-C R^2} h^D$ for some
finite $D$. Indeed start at radius $c_0\sqrt t/R$ within the
doubling range. In the scalar Brownian clock representation,
requiring confinement over the whole clock interval at this
narrow radius would be too costly if done by a single fixed-radius
estimate without scaling. Instead use Brownian scaling: at the
left clock endpoint $\lambda t$ hit the inner half of the target
window, at cost at least $c R^{-1}e^{-CR^2}$, then remain in the
remaining half-width up to $\Lambda t$ at cost at least
$c e^{-C R^2}$. For the latter bound divide the scaled interval
into $O(R^2)$ pieces of duration comparable to $R^{-2}$, requiring
on each piece return to the central quarter and confinement in
the half-width. Brownian scaling gives a fixed positive probability
per step uniformly for the bounded scaled drift $-\sqrt t/2$
(start the first step in the central quarter). The random clock
requires no independence. Iterate doubling down from this radius
if $h$ is smaller; monotonicity suffices otherwise.

Consequently for $M\ge1$,
$$
 \pi_{t,x}(|Z|>M)
 \le C h^\nu+C e^{C R^2}h^{-D}e^{-c M^2}.
$$
Indeed average the price-continuity estimate on the window and
use the unconditional bounded-SDE tail. Taking $h=e^{-\epsilon M^2}$
with small fixed $\epsilon$ gives a Gaussian tail for $M>C'R$.
Thus $\pi_{t,x}(|Z|^k)\le C_k R^k$ for every fixed $k$.
This argument is independent of the branch representation.
In particular the scaled density $f$ satisfies
$\int(1+Z^2)^{p/2} f^2\le C R^p$ for $p=9/8$ by Hölder
with moment order $3p/2$ and the fourth power integral.
This supplies the central energy input even if some inverse
branches stay far from the starting point.

## 2. Concentrate a feature instead of a signed coordinate

For the median selection use the same good dates and prices as in
the linked proof. At base $(t,x)$ apply the map $F(t,x,y)/\sqrt t$
to both laws in its total variation comparison. On the comparison
law the difference from $F(s,l,y)/\sqrt t$ is bounded uniformly
by $C(\sqrt\tau+\tau)$ by the parameter assumptions. Hence the
variance of the mapped comparison law is at most $C\tau^{-1/50}$.
The median calculation gives for $a(t,x)=\pi_{t,x}(F(t,x,\cdot))$
(here $a$ denotes a feature mean only)
$$
 \pi_{t,x}(|F-a|^{7/4})\le C t^{7/8}.
$$
Define $c_j=b_j(t,x,a)$ and $d(y)=\min_j |y-c_j|/\sqrt t$.
The inverse identity implies $d(y)\le C|F-a|/\sqrt t$.
All centers grow at most linearly in $1+|x|$ by Section 1 and
the map bounds. In particular
$\pi(d^{7/4})\le C$ and the covariance cost in the calibrated
clock is $O(t^{\alpha'/2})$ by subtracting $v(t,x,a)$, for
$0<\alpha'<\min(\alpha,1/16)$ with $\alpha$ a Hölder exponent of $v$.

## 3. Keep every branch in the floor

Use the same clock $R^{2-\nu}+t^{\alpha'/2}R^2$ as in the
[folded proof](FOLDED_MEDIAN_ENTRANCE.md). Neighboring conditional
laws in the clock window are weakly close against all bounded
smooth tests with two bounded scaled derivatives. For the following step a cutoff of the feature suffices.
Specifically take a Lipschitz cutoff equal to one for
$|F(t,x,y)-a(t,x)|\le K\sqrt t$ and zero beyond $2K\sqrt t$.
In base coordinates it is uniformly Lipschitz. Smooth it with
a fixed sufficiently narrow kernel before applying the weak test
bound. Its expectation remains bounded below on the neighboring
law. The change of the feature itself is $O(\sqrt t)$, so the
neighboring feature mean differs by $O(\sqrt t)$ by the moment
estimate. Thus each labeled center moves by $O(\sqrt t)$, whether
or not a genuine inverse exists on that branch at the new level.

The remaining estimates of the folded proof apply with the union
of finitely many intervals: total length at most $2nM$ at scaled
radius $M$, and the sum of $n$ polynomial floors with exponent
$9/8$ divided by $n$ is comparable to $(1+d^2)^{-9/16}$.
The weighted squared tail decays as $M^{-1/24}$ by the fourth
power bound and the $7/4$ moment. The convolution derivative
bounds, polynomial metric growth, central entrance and critical
closure therefore give path uniqueness. No selection of a
preferred branch or lower bound on its probability was used.

For example any fixed continuous piecewise affine feature with
finitely many pieces and nonzero slopes admits such maps: clamp
the feature value to each piece's image and apply its affine
inverse. Breakpoints can be unrelated to $y_0$. A bounded positive
Hölder function of this feature need not be symmetric. The result
retains the local Fisher and feature-variance tests and does not
establish (H), (L), (C) alone. No Lean verification is claimed.
