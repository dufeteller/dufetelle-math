# Direction of possible conditional variance layers

## Statement

Use the setting of [two-moment localization](TWO_MOMENT_LOCALIZATION.md)
but **remove the spatial derivative assumption on the second moment**.
Retain $\operatorname{Lip}_x n\le Ct^{-\kappa}$ for $\kappa<1$
and its time condition on the multiplier. Set
$v=R[V^2]-n^2$, $x_l=x_0\pm l$ on each outward ray and
$h=t/(1+l)$. On the good dates of
[conditional translations](CONDITIONAL_TRANSLATIONS.md), the
following direction is automatic for every fixed $K$:
$$
 \sup_{l\ge0,\ 0\le z\le Kh}
 [v(t,x_l)-v(t,x_{l+z})]_+\longrightarrow0. \tag{1}
$$
This part needs no one-sided assumption. For uniqueness it therefore
suffices to add the opposite test
$$
 \sup_{l\ge0,\ 0\le z\le h}
 [v(t,x_{l+z})-v(t,x_l)]_+\longrightarrow0 \tag{2}
$$
in measure on shrinking time slabs. One can equivalently use the
second moment in (2), since the first moment has vanishing variation
at this scale. Neither a rate nor spatial differentiability of the
second moment is required. The conclusion is equality of the joint
laws at every date and then of trajectory laws under the retained
strip and entropy assumptions.

## 1. Compact profiles without a second moment modulus

Take any good sequence of dates tending to zero and outward prices
$l$, and use the signed outward coordinate $w$ about $l$ at scale
$h$, extending across the origin if necessary. Write $Q_j(w)$ for
the price density at the rescaled point divided by its value at
the center. By section 1 of two-moment localization, a subsequence
converges locally uniformly to a positive nonincreasing $Q$, with
$Q(0)=1$. This uses only the scalar estimates and transition order.

In addition $Q$ is log convex. Indeed approximate the scalar
density by a mixture of Gaussians over the last $Ah^2$ for arbitrary
fixed $A$. The integrated freezing error divided by the central
density is $o(1)$ on each scaled compact by the scalar normalization
and kernel bounds in conditional translations. Each component with
variance at least $cAh^2$ satisfies the log convex midpoint
inequality up to the factor $\exp(C z^2/A)$ for scaled shifts $z$.
Cauchy-Schwarz gives the same inequality for the mixture. Pass to
the limit first in the sequence and then in $A$. Continuity gives
log convexity.

The scaled conditional variances also have a locally uniform
subsequential limit $v_*(w)$. Here no derivative of $v$ is needed.
Use the joint Gaussian mixture over the last $h^2$, with the
$O(t^{-\kappa})$ covariance Lipschitz bound as in
[midpoint affinity](SCALAR_MIDPOINT_AFFINITY.md). Its error in
factor $L^1$, divided by the central scalar density, is $o(1)$
uniformly on scaled price compacts. The mixture itself has bounded
scaled price derivative in the same norm: differentiating a Gaussian
costs $C/h$ times a wider Gaussian, the scale change contributes
$h$, and (3) of conditional translations integrates the wider kernel.
Dividing by the mixture marginal, bounded below after normalization,
gives an equi-Lipschitz approximation of the sections in factor
$L^1$. Testing by bounded spatially Lipschitz $V^2$ gives the
claimed compactness. Put $B=Qv_*$. Then $0\le B\le C Q$.

## 2. The moment equation fixes the direction

For clarity denote the scaled forward time by $u$, so the physical
date is $s=t+h^2 u$. Use the notation $M_\phi(u)$ and
$A(u)=\int_0^u a(t+h^2 j,x_l)\,dj$ from two-moment localization.
Suppress sequence indices. On any fixed price compact the first
moment is $n(u)+o(1)$, where $n(u)$ is its central value.
The frozen multiplier test with a nonnegative test of positive
mass still gives $n(u)=n(0)+O(u)+o(1)$ since the second moment
is bounded. Although the second moment need not be spatially
constant, the same test with the squared multiplier gives
$$
 \int Q_u(w)n_2(s,x_{l+hw})\psi(w)\,dw
 =\int Q_0(w)n_2(t,x_{l+hw})\psi(w)\,dw+O_\psi(u)+o(1)
$$
for every smooth compact test. In this formula $x_{l+hw}$ uses
the signed extension of the ray. Both tests follow by the
mollification at scale $h$ in the linked proof. Only boundedness
of the next moment is used for this weak time estimate.

Subtracting $n(u)$ times the scalar increment from the first
moment equation now gives
$$
 [n(u)-n(0)]M_\phi(0)
 =\frac{A(u)}{2n(0)}\int Q_0(w)v(t,x_{l+hw})\phi''(w)\,dw
 +O_\phi(u^2)+o(1).
$$
Eliminate the common coefficient using a second test of positive
limiting mass. Divide by $A(u)\ge a_-u$, pass along the sequence
at fixed $u$ and then let $u\downarrow0$. This gives
$$
 B''=\lambda Q
$$
in distributions, with one constant $\lambda$. In particular $B$
is twice continuously differentiable. A negative $\lambda$ is
impossible since $Q\ge1$ on the negative half-line and $B\ge0$.
For $\lambda=0$ the nonnegative affine $B$ is constant, so $B/Q$
is nondecreasing. Otherwise $B$ is convex and bounded on the
positive half-line. Its derivative increases to zero there and
its limit $b$ at positive infinity exists and is nonnegative.
Integrating twice by Tonelli gives
$$
 v_*(w)=\frac{b}{Q(w)}
       +\lambda\int_0^\infty z\,\frac{Q(w+z)}{Q(w)}\,dz .
$$
Each ratio in this integral is nondecreasing in $w$ by log
convexity, and so is the first term. Thus every possible limiting
variance profile is nondecreasing. Compactness proves (1).

## 3. Returning to the entropy argument

Assume (2). For any fixed multiple of $h$, subdivision gives
the same upper-increment bound since nearby scales are comparable.
Together with (1) this gives two-sided vanishing oscillation on
scaled compacts, using both rays when crossing the origin.
All assertions here can be taken along sequences on good dates
where the numerical supremum in (2) tends to zero: convergence
in slab measure permits such a restriction by a diagonal choice
of tolerances. Thus $v_*$ is constant. Where $v_*(0)>0$,
$B''=\lambda Q$ implies $Q''=(\lambda/v_*(0))Q$. Positivity and
monotonicity give a single exponential or constant. This is exactly
the high-variance midpoint conclusion in two-moment localization.
Its averaged gradient proof only needs the first moment Lipschitz
bound and this midpoint conclusion on slightly enlarged cells.

One change is necessary for the cutoff in the entropy calculation.
Smooth $v$ spatially at the variable radius $h(t,x)=t/(1+|x-x_0|)$
using a smooth unit-mass kernel supported in $[-1,1]$. Write
$\bar v$ for the result. On good dates the two-sided oscillation
estimate gives
$$
 \|\bar v-v\|_\infty=o(1),\qquad
 |\partial_x\bar v(t,x)|\le o(1)/h(t,x)
$$
uniformly, since the differentiated kernel has integral zero
and $L^1$ norm at most $C/h$ using $|h_x|\le t$.
Use a squared cutoff based on $\bar v/d$ for fixed small $d>0$.
The low region then has $v\le3d$ and the high region $v\ge d/2$.
The additional cost in $tE'$ is bounded by
$$
 o_d(1)t\int qH^2/h^2\le o_d(1) E Y ,
 \qquad Y=1+\log(1/E).
$$
Indeed $t/h^2\le C(1+l^2)/t$, the scalar Gaussian tail gives
$\int qH^2 l^2/t\le CEY$, and $Y\ge c/t$ in the contradiction
argument. On discarded dates use the unrestricted signed bound
from two growth estimates, with no spatial cutoff. Their logarithmic
frequency vanishes. The backward integration in two-moment
localization now applies without a second moment derivative.

The direction in (1) alone does not force constancy. For instance
$Q=1+e^{-w}$ and $B=1$ obey the limiting equation and give a strictly
increasing ratio. This illustrates the limitation of the equation,
not a realized calibrated law. The first moment derivative, (2),
global score, multiplier time condition, bounded ellipticity and
other strip hypotheses remain additional. No Lean check is claimed.

[First moment dynamics](FIRST_MOMENT_TIME_RIGIDITY.md) eliminates the time source in the variance equation on typical dates.
