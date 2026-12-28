# Deriving local regularity of the reference mean from the score test

## Conditional theorem

In [averaged scores](AVERAGED_SCORE.md) remove the bound
$|n_x|\le C/\sqrt t$. Strengthen the time part of its test
to an essential supremum:
$$
 \operatorname*{ess\,sup}_{0<t<t_*}
 \int q(t,x)\exp\{\lambda\Lambda(tK(t,x)^2)\}\,dx<\infty,
 \qquad \Lambda(v)=v\log^{1+\delta}(e+v),\quad\lambda,\delta>0 .
 \tag{1}
$$
Keep its other assumptions, including the bounded elliptic
joint model, matched finite initial labels, strip regularity,
mixed trace and scaled competitor density power bound. The price
target is the full (H). Then the one-time and trajectory laws
coincide. A sufficient condition for (1) is
$tK^2\le C(1+|x-x_0|/\sqrt t)^{2-\epsilon}$ with $\epsilon>0$.
This latter condition needs no separate mean derivative test.

Here $P,R$ are the competitor and reference conditional densities,
$K^2=1+\int(P+R)|\nabla\log R|^2dy$ and $n=R(V)$.
The proof below supplies the quantitative finite moments and
trace inputs used in averaged scores. It does not show that
the dyadic time average alone implies them.

## 1. Local coefficient bounds

Use the scaled variables of [finite moments](FINITE_SCORE_TRACE.md)
on $1/4\le\theta\le3$ with physical time $s\theta$.
Use $z$ for a scaled joint point and $d(z)$ for its distance
to the nearest scaled starting label. Set $D=1+d(z)$.
All initial labels have price coordinate zero. The scaled scalar
price density on price intervals of radius two around the first
coordinate of $z$ is bounded below by $c\exp(-C D^2)$
by uniform ellipticity and the spatial Lipschitz bound in (H).
The scaled mean $n_s$ satisfies $|\partial_x n_s|\le
C\sqrt s(1+K)$ by differentiating the conditional expectation.
Consequently for a.e. scaled time, on any such interval $I$,
$$
 |\{|\partial_x n_s|>u\}\cap I|
 \le\min(4,C\exp(CD^2-cu^2)),\qquad
 \|\partial_x n_s\|_{L^p(I)}\le C(D+\sqrt p),\quad p\ge2.
 \tag{2}
$$
Indeed split the tail integral at a sufficiently large multiple
of $D$. Only the linear lower bound on $\Lambda$ is used here.

On balls of radius $\rho=c_0/D$ the rescaled joint covariance
matrix has a uniform spatial half-Hölder constant in unit ball
coordinates. To see this, integrate the tail bound over a price
interval of length $h\le 2\rho$ to obtain oscillation at most
$C h(D+\sqrt{\log(4/h)})\le C'(h/\rho)^{1/2}$.
The other coefficients are bounded spatially Lipschitz and the
mean is separated from zero. The bound is uniform in time.
Moreover the spatial derivatives of the matrix on the unrescaled
ball in slab coordinates have $L^p$ norm at most $C(D+\sqrt p)$
for every $p\ge2$ by (2). The drift in the rescaled SDE is
bounded. The estimates concern the reference only.

## 2. Local transitions, including entry from outside

We detail the localization because simply disregarding paths
that leave a ball need not give an upper density estimate.
Extend the coefficients on the radius-$\rho$ ball about $z$
to all space by radial projection. After scaling by $\rho$
in space and $\rho^2$ in time they are uniformly elliptic
and spatially half-Hölder with bounded drift. Their kernels have
uniform upper Gaussian bounds and a lower bound $c/r$ at
distances $\le c_1\sqrt r$ in elapsed slab time $r\le c_2\rho^2$.
The frozen parametrix proof of finite moments applies with
error kernel $C r^{-3/4}$ times a wider Gaussian in unit
variables instead of $C r^{-1/2}$: the extra spatial factor
is the half power of displacement. Convolution on the time
simplex gives successive factors $C^j r^{j/4}/\Gamma(1+j/4)$
up to a fixed constant. This gives both bounds at small times.
Equivalently one may first apply the argument to spatial
smoothings and pass by uniqueness of the fixed strip dynamics.

For starts and ends inside the radius-$\rho/4$ ball, subtract
the contribution after first exit from the full ball. The
extension upper bound gives cost at most
$C r^{-1}\exp(-c\rho^2/r)$ since the exit is separated from
the endpoint. Thus the killed kernel has the same near-diagonal
lower estimate after reducing $c_2$. Chaining balls along the
segment gives a lower bound $c r^{-1}\exp(-C|y-y'|^2/r)$
for starts and ends in the radius-$\rho/8$ ball. For the chain
use $O(1+|y-y'|^2/r)$ equal steps and balls of a sufficiently
small fixed multiple of the square root of the step length.

For the original upper bound with endpoint within $\rho/8$,
consider successive entries at radius $\rho/2$, each after an
exit at radius $\rho$. A start inside $\rho/2$ first contributes
its killed kernel, at most the extended Gaussian. For a start
outside $\rho/2$ wait until first entry. Each entry contributes
at most $C r^{-1}\exp(-c\rho^2/r)$ to the endpoint density
from the part killed at the next exit, uniformly in remaining
time. The expected number of entries is bounded by a geometric
series since after each entry the probability of exiting again
within $r$ is below $1/2$ for small $c_2$, by bounded
characteristics. These arguments can be made for endpoint
sets and then densities. They use the strong Markov property
of the reference dynamics with its deterministic mean fixed.
In particular the bound from an arbitrary start is $C/r$.

Taking $r=c_2\rho^2$ gives the slab upper bound $C D^2$
at $z$ on $[1/2,5/2]$. For a lower bound, a fixed-radius
ball around the nearest label at time $1/4$ contains a fixed
positive mass. From each point there to $z$ use $C' D^2$
steps over the available time, increasing the fixed constant
so that the near-diagonal estimates apply. Along the segment
the admissible radii are at least $c/D$. Integrating over the
intermediate balls gives $c\exp(-C D^2)$. These lower bounds
suffice for the initial entropy trace, and the polynomial upper
bound together with Gaussian displacement tails gives the
scaled reference $L^{3/2}$ bound.

## 3. Quantitative moments

In the cylinder iteration of averaged scores take the outer
radius $c D^{-2}$ with $c$ small. With $b$ the inner radius
of an iteration and $M$ the fixed large dilation constant, all
starts within $M D b$ are in the lower-bound region of the
local kernel. Outside this region the Gaussian upper estimate
and the entry remainder cost at most
$C b^{-2}\exp(-c'M^2D^2)$, but at very small $b$ one must
keep track of the prefactor. One convenient choice is to run
the iteration at radii
$$
 b_i=c D^{-2}(M D)^{-i},\qquad
 1\le i\le N=\lceil C_1\log(e+D)\rceil .
$$
Here $c$ is fixed independently of $M$ and chosen so that
$b_0\le \rho/16$. For these radii
$\log b_i^{-2}\le C_2(1+\log M)\log^2(e+D)$.
Choose the contraction exponent as in finite moments from the
uniform Gaussian constants, then $C_1$, then $M$. The exponential
dominates this prefactor and the inverse of the central density
uniformly since $\log^2(e+D)/D^2$ is bounded. The entry
remainder has the same estimate since $\rho/b_i\ge M D$.

For precision, compare transitions from the same time
$\theta-2b_i^2$ to the center and to any point of the radius
$b_i$ cylinder. On the inner starting region, the ordinary
Gaussian upper term is bounded by the center lower kernel
to a fixed power $\eta\in(0,1)$ times a wider normalized
Gaussian to power $1-\eta$, up to constants. Hölder gives
$S_{b_i}\le C r_*^\eta S_{b_{i-1}}^{1-\eta}+C r_*$,
where $S_a$ is the supremum of the reference density on the
radius-$a$ cylinder and $r_*$ the center value. The initial
log ratio is $O(D^2)$ by the preceding bounds. Thus after
$N$ iterations the ratio is bounded by a fixed constant.
Repeating at neighboring points yields two-sided comparability
on cylinders of radius $\exp(-C_3\log^2(e+D))$, decreasing
the radius by increasing $C_3$.

The gradient estimate used in averaged scores needs a modification
because the matrix derivatives now have only local power bounds.
On a radius-$h$ cylinder scaled to unit size the principal
freezing error is $O((h/\rho)^{1/2})$. The divergence drift,
including matrix derivatives, has space-time $L^p$ norm
at most $C h^{1-1/p}(D+\sqrt p)$: the derivative of the
mean depends only on price, and (2) applies at a.e. time.
Take $p\ge4$ and
$h=c p^{-2}\exp(-C_4\log^2(e+D))$. The drift norm is
uniformly bounded and the freezing error times $Cp$ is at
most $1/8$ for sufficiently small $c$ and large $C_4$.
In the localized equation, every matrix derivative from a
cutoff multiplies the density, bounded by the cylinder supremum.
Thus the same nested cutoff estimate gives the gradient norm
$Cp h^{4/p-1}$ times that supremum. The only term with the
unknown gradient on the right is the absorbed principal error.

The shell argument of averaged scores now has $p^2$ instead
of $p$ in the reciprocal radius. This changes only a polynomial
factor in the order. The scaled joint log score still has
$L^m$ norm at most $\exp(C\log^2(e+m))$ under the sum of
the two laws on the slab. The Gaussian tails and competitor
density power estimate used in the transfer are unchanged.
The lower bound and mixed trace give the entropy trace sequence.
The forward and backward bounds on $\log(1+\log(1/E))$ of
averaged scores now apply: the lower bound is of order at
least $\sqrt{\log(1/t)}$, the upper bound is at most a constant
times $(1+\log(1/t))^{1/(2+\delta)}$. This contradiction proves
one-time equality. The retained fixed-strip identification
and continuity give equality of trajectory laws.

The argument removes a separate mean derivative hypothesis
under the strengthened temporal version (1). It does not derive
that score test under (H), (L), (C), and does not cover the
unbounded or degenerate families. This is an analytical note,
not a Lean verification.

[A reference-only score form](REFERENCE_SCORE_FORM.md) absorbs a small relative Fisher cost and avoids testing the score under the competing law.
