# One inverse conditional moment suffices for interior comparison

[Initial price wings](INITIAL_WINGS.md) treats a nonlinear region reaching time zero under additional assumptions.

## Result and limitations

Use the bounded real-factor coefficient assumptions, price atom and
scalar density estimate of [the parabolic metric proof](PARABOLIC_METRIC.md),
with no restriction on the finite multiplier contrast. Assume the
time-price set where the multiplier varies with the factor is contained
in a compact subset of an open interior rectangle. On that rectangle
assume the common price density is continuous and strictly positive,
the bounded normalized multiplier $V$ is jointly continuous and
bounded below by a positive constant, and one reference conditional
law $P_{t,x}$ has locally uniform second moment tails. Replace the
mean oscillation assumptions on all its test averages by the following
single condition:
$$
 N(t,x)=\int V(t,x,y)^{-1}dP_{t,x}(y),\qquad
 \partial_t N\ge-\mu
$$
in distributions, for a positive locally finite measure satisfying
$\mu(Q_r)=o(r)$ uniformly on compact subrectangles. The boxes have
time length $r^2$ and spatial length $r$. The opposite inequality
$\partial_t N\le\mu$ works too. In particular a one-sided bound by
a locally $L^{3/2}$ function suffices by Hölder and absolute continuity
of its power integral. Local vanishing mean oscillation of $N$ alone
is another alternative, without any derivative assumption.

Then every calibrated weak competitor with the same initial law
has the same continuous path law. This uses the analytical parabolic
metric theorem. The compact interior localization excludes a multiplier
that is nonlinear right up to the initial price atom. None of these
additional regularity assumptions is asserted under HLC.

## Compactness of conditional laws without gradient estimates

Consider any sequence of shrinking parabolic boxes with centers
$(t_n,x_n)$ tending to an interior point $(t_*,x_*)$. Write $r_n$
for the scales and $z=(x-x_n)/r_n$. Use the clock
$$
 s=r_n^{-2}\int_{t_n}^t a(u,x_n)/2\,du .
$$
It is uniformly bi-Lipschitz in rescaled time. The rescaled equations
on every fixed bounded box are, for each smooth compact factor test
$\phi$,
$$
 (u_n)_s=(v_n)_{zz}+r_n(B_n)_z+r_n^2 D_n,\quad
 u_n=q_n P_n(\phi),\quad
 v_n=q_n\frac{a(t,x)}{a(t,x_n)}
        \frac{P_n(V_n\phi)}{P_n(V_n)} .
$$
The bounded remainders follow by testing the joint forward equation
as in [the interior scaling argument](BLOW_UP.md). The ratio of targets
converges uniformly to one by (H). The scalar densities converge
locally uniformly to $q_*>0$. Put $V_*=V(t_*,x_*,\cdot)$ and
$\Phi(P)=V_* P/P(V_*)$. Local tightness and continuity allow replacement
of $v_n$ by $q_*\Phi(P_n)(\phi)$ with locally uniform error tending
to zero. No temporal continuity of the target is needed.

On compact boxes the values of $P_n$ are confined up to null sets
to a compact metrizable set of probabilities by tightness. Extract
a Young measure $\Lambda_{s,z}$ on these probabilities. For example
take weak-star limits of a countable dense family of continuous
functions on that compact set and use positivity, normalization and
Riesz representation, then diagonalize. A single compact set suffices
for the exhaustion by starting with the conditional range on a fixed
compact neighborhood of the limiting point. Expectations below are
under this Young measure at one section.

For every such test,
$$
 E[P(\phi)\Phi(P)(\phi)]=E[P(\phi)]\,E[\Phi(P)(\phi)].
$$
Indeed on an interior interval form a primitive $(U_n)_z=u_n$
with $(U_n)_s=(v_n)_z+r_n B_n+r_n^2\int_0^z D_n(s,w)dw$.
Center a spatial primitive against a fixed unit-mass bump and adjust
its additive time function by integrating the desired right side
against that bump. On a bounded box containing zero these primitives
are uniformly bounded. They are strongly precompact locally in
$L^2$: spatial smoothing costs $O(\delta)$, then time smoothing
at scale $\delta^2$ costs $O(\delta)$ by the primitive equation.
At fixed smoothing scale compactness is immediate. For every smooth
compact test $\chi$ the product identity is
$$
 \int\chi u_n v_n=
 \tfrac12\int\chi_s U_n^2-\int\chi_z U_n v_n+O_\chi(r_n).
$$
It follows by integration by parts after mollification. The right
side converges to the corresponding expression for the limits,
which satisfy the primitive equation without remainder. Divide by
$q_*^2$ to obtain the covariance identity. A countable dense test
set and uniform approximation give it simultaneously for all
continuous compact tests. At each good point extend to bounded
Borel tests by approximation in $L^1(E[P])$ with a common sup bound,
using $\Phi(P)\le C P$. This extension is made after passing to
the limit, without differentiating indicators in the original equation.

## Why the Young measure is a point mass

Partition the factor space into finitely many Borel cells on each
of which $v_i\le V_*\le(1+\eta)v_i$ for some $v_i>0$.
Allow arbitrary refinements, put $P_i=P(\text{cell }i)$,
$H_i=\Phi(P)(\text{cell }i)$, $\pi_i=E[P_i]$, $M=P(V_*)$.
Omit cells of zero $\pi_i$, which have zero mass almost surely.
The diagonal covariance identities alone give
$$
 E\left[\frac1M\sum_i\frac{P_i^2}{\pi_i}\right]
 \le\sum_i\frac{E[P_i H_i]}{v_i\pi_i}
 =\sum_i\frac{E[H_i]}{v_i}
 \le(1+\eta)E[1/M].
$$
Subtract $E[1/M]$. Since both mass vectors sum to one, this bounds
$E[M^{-1}\sum_i(P_i-\pi_i)^2/\pi_i]$ by $\eta E[1/M]$.
Refine by any given Borel set $A$ and its complement. Cauchy-Schwarz
bounds $|P(A)-E P(A)|^2$ by the sum of squares just estimated.
Sending $\eta$ to zero gives zero variance for $P(A)$. A countable
determining family now proves the claim. In particular the conditional
kernels converge narrowly in local measure along the subsequence
(the distance to the limiting kernel tends to zero by simple-function
approximation in the compact range). All bounded continuous test
averages converge strongly in every finite local $L^p$.

## Inverse moment and return to the original equation

The limit is an entire solution $P_s=\Phi(P)_{zz}$.
The weak equation extends to bounded Borel factor tests by equality
of finite signed measures for each space-time test. Thus
$$
 \partial_s P(1/V_*)=\partial_{zz}(1/M).
$$
The rescaled $N$ converges locally in measure to $P(1/V_*)$, by the
same tightness and freezing argument. Its rescaled time derivative
is bounded below by the negative pushforward of $\mu/r_n$ under the
space-time change. Indeed in testing the derivative, the clock
Jacobian cancels the time derivative of the inverse clock, leaving
only the spatial factor $1/r_n$. Lipschitz time tests are admissible
by smooth approximation since $N$ is bounded and $\mu$ locally finite.
On fixed boxes this bound tends to zero by the assumed density
condition. Consequently $\partial_{zz}(1/M)\ge0$. The reverse
inequality gives concavity instead. Under the VMO alternative the
limit of $N$ is constant by bounded distortion of boxes, giving
equality to zero.

A bounded convex or concave function on the whole line is constant.
For the distributional statement mollify in time and space and
then pass to the limit. Hence $M$ depends only on time. Changing
clock by the integral of $1/M$ leaves the full past available and
reduces to independent heat equations at the frozen levels. The
[constant-mean heat proof](LEVEL_METRIC.md) identifies the kernel
as constant in space and time.

If a smooth conditional test average failed locally uniform VMO,
an offending sequence of boxes would now converge strongly to a
constant on a fixed enclosing rescaled box. The clock distortion
is bounded above and below, contradicting the original oscillation.
Multiply the averages by a smooth cutoff equal to one on the compact
nonlinear region and supported inside the rectangle. This yields
the bounded global VMO extensions of the parabolic metric criterion.
That argument identifies the one-time laws, then the common-denominator
cylinder restarts identify path laws. The compactness and scalar
reduction here are analytical. The Lean addition covers finite
partition algebra only.
