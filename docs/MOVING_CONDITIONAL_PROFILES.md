# Moving conditional profiles without a forward Harnack comparison

Use the SDE and coefficient assumptions of
[two-weight entrance](TWO_WEIGHT_EXACT_ENTRANCE.md).
This supplies its two inputs by a different criterion, allowing
measurable time variation of a Gaussian model's coefficients.

## 1. Failure of the fixed-coordinate comparison

Take $V=1$, deterministic bounded $a(t),s(t)$ bounded away from
zero, zero factor drift, and deterministic $|\rho|\le r<1$.
Put
$$
 A=\int_0^t a,\quad C=\int_0^t\rho s\sqrt a,\quad
 S=\int_0^t s^2,\quad b=C/A,\quad D=S-C^2/A.
$$
The conditional factor law is Gaussian with variance $D$ and mean
$m(t,x)=y_0+b(t)(x-x_0+A(t)/2)$ by joint Gaussian regression.
If $b(t)\ne b(u)$ for $t<u$, set $y=m(t,x)$ and send $x$ to
infinity. Then $\pi(t,x,y)/\pi(u,x,y)$ tends to infinity.
Thus even the identical-space part of the comparison of
[future averaging](FUTURE_CONDITIONAL_AVERAGING.md) fails whenever
the slope changes on arbitrarily close dates. For instance take
$a=s=1$, $\rho(t)=t/(2T)$, giving $b=t/(4T)$.
This refutes the necessity of that sufficient condition, not uniqueness.

## 2. A profile criterion

Suppose one reference density admits a finite decomposition
$$
 \pi(t,x,y)=t^{-1/2}\sum_{j=1}^n
 f_j(t,x,(y-m_j(t,x))/\sqrt t)
$$
into nonnegative profiles of total mass one after summation.
Centers are locally Lipschitz on positive strips and satisfy
$$
 |m_j-y_0|\le C\sqrt t R,\quad
 |\partial_x m_j|\le C,\quad
 \sqrt t|\partial_t m_j|\le C R,\qquad
 R=1+|x-x_0|/\sqrt t .
$$
The profiles, viewed as functions of the third variable $z$, range
in a relatively compact subset of $H=L^2((1+z^2)^2dz)$.
For each smooth compact test $\varphi$, require uniform continuity
of $\int f_j(t,x,z)\varphi(z)dz$ in the following sense: differences
tend uniformly to zero as
$|\log(u/t)|+|x'-x|/\sqrt t\to0$.
There is no lower bound on an individual profile or its mass.

Then the nonlinear path laws agree. Indeed the first polynomial
moment bound in the two-weight proof holds with power four by
translation, the center bound and the uniform $H$ norm. For the
second input, compactness upgrades the stated test continuity to
uniform $H$ continuity: otherwise take a violating sequence and
extract strongly convergent subsequences of both profiles. The
test limits identify the two limits, a contradiction.

## 3. Construct the metric

For arbitrary small $\delta>0$, average the profiles in $u,x'$
with smooth nonnegative probability kernels supported in
$(1-\delta)t<u<t$, $|x'-x|<\delta\sqrt t$, keeping the profile
coordinate fixed. Use rescaled fixed kernels. The averages
approximate uniformly in $H$, and their $H$ derivatives in $t,x$
are bounded by $C_\delta/t,C_\delta/\sqrt t$ respectively, by
differentiating kernels. The mass sum is unchanged.

Next multiply by a common smooth cutoff in $z$ on an expanding
compact interval and convolve there with a compact smooth
probability kernel of small radius. The error is uniformly small
in $H$ by compactness of the original family, uniform boundedness
of these operators on $H$ and the averaging approximation.
Denote the resulting profiles by $g_j$. Their combined mass $M$
is uniformly close to one since integration is continuous on $H$.
They have a fixed compact support and bounded first $z$ derivatives,
and their parameter derivatives in supremum norm have the same
time and space scales as above by Cauchy–Schwarz. Normalize and
add a floor in each moving coordinate:
$$
 r_j=(1-\eta)g_j/M+(\eta/n)c(1+z^2)^{-2}
$$
with $c$ the normalizing constant. Let $r$ be assembled like $\pi$
with these profiles. By weighted Cauchy–Schwarz for the finite sum,
$$
 \int(\pi-r)^2/r\,dy
 \le\sum_j\int (f_j-r_j)^2/r_j\,dz
 \le (n/(c\eta))\sum_j\|f_j-r_j\|_H^2.
$$
Choose $\eta$ small and the approximation errors at most $\eta$.
This achieves any prescribed tolerance without requiring separated
centers.

The compact support of $g_j$ and polynomial floors give bounded
$|\partial_z\log r_j|+|z\partial_z\log r_j|$. Parameter log
derivatives at fixed $z$ are bounded by $C/t,C/\sqrt t$.
After insertion of the moving coordinates the log derivatives
of the sum are convex averages of component log derivatives.
Thus $w=1/r$ satisfies
$$
 t|\partial_t\log w|+t|\nabla\log w|^2\le C R .
$$
The floor gives the required polynomial upper bound in space
and inverse time. Bounded profiles give the lower bound on strips,
and the spatial log derivative gives the translation bound.
This is the subcritical case $\gamma=1/2$ of the two-weight theorem.

## 4. Gaussian check

In Section 1, $(1-r^2)S\le D\le S$, $|b|\le C_0$ and
$|b'|\le C_0/t$ almost everywhere. Also
$D'=s^2-2b\rho s\sqrt a+b^2a$ is bounded. Hence the stated
center bounds hold, and $D/t$ stays in a compact positive interval
and is Lipschitz in log time. The rescaled centered Gaussian profiles
form a compact continuous family in $H$. Thus this example satisfies
the new criterion even though its fixed-coordinate comparison fails.

The Gaussian example checks the analytic assumptions for a linear
calibrated case. The criterion itself allows nonlinear multipliers
under the parent assumptions. Compactness and continuity of the
moving profiles are not derived here from (H), (L), (C). This is
an analytical proof without Lean verification.
