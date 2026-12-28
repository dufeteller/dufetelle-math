# Finite score moments instead of the joint exponential test

## Conditional result

Take the bounded uniformly elliptic real-factor setting of
[the full scalar form](FULL_TARGET_FORM.md), with (H), uniform
spatial Lipschitz primitive coefficients, strict uniform correlation
gap, matched finite initial levels and the positive-strip entropy
identities and cutoff hypotheses. Use the joint small-time
$L^1$ trace of [mixed trace](MIXED_TRACE.md) and the uniform
scaled space-time $L^{3/2}$ bound for the competing density as
in [score lower bound](SCORE_LOWER.md). These two inputs are
used before any joint exponential score hypothesis.

Delete the joint exponential score assumption. Write $p,r$ for
the competitor and reference joint densities, $P,R$ for their
conditional factor densities and $q$ for the price density.
Retain the following conditional score bound at small times:
$$
 \operatorname*{ess\,sup}_x\int(P+R)|\nabla_{x,y}\log R|^2\,dy
 \le C/t .
 \tag{1}
$$
Keep local integrability in time of the corresponding supremum
on remaining positive strips or the existing fixed-strip entropy
comparison there. Then the one-time and path laws agree.
No smallness of $C$ is required. The order $1/t$ in (1) is
stronger than the backward integral requirement previously used.
Thus this is an alternative set of sufficient conditions.
In particular (1) is a pair assumption not established from
the primitive hypotheses.

## 1. A local estimate for the reference density

The reference mean $n=R(V)$ has $|n_x|\le C/\sqrt t$
by differentiating the conditional expectation and using (1).
With this mean fixed, the joint diffusion matrix on each rescaled
strip is spatially Lipschitz with a uniform constant. More
precisely use time $t=s\theta$ and both spatial coordinates
divided by $\sqrt s$ after translating the initial price to zero.
Write $r_s,p_s$ for the normalized densities and $d(z)$ for
distance to the nearest scaled starting site. In these coordinates
on $[1/4,3]$ drifts are bounded and ellipticity and spatial
Lipschitz constants are uniform. The reference transitions have
two-sided Gaussian bounds with uniform constants. They apply
to the fixed deterministic mean: the forward equation is in
divergence form with bounded lower-order flux since the diffusion
matrix has bounded spatial derivatives. Equivalently, freezing
the covariance at the terminal spatial point gives a Gaussian
kernel with time-integrated covariance. The backward operator
error is bounded by $C h^{-1/2}$ times a wider Gaussian at
duration $h$, by the Lipschitz difference times the Gaussian
second derivative and the bounded drift times the first.
Iteration gives on bounded intervals an upper Gaussian bound
and a correction of order $O(\sqrt h)$ times a wider Gaussian
by the beta integral convolution series. This gives the lower
bound near the diagonal for small durations, then the global
lower bound by chaining balls of radius proportional to the
square root of the substep. The bounds pass by spatial and
temporal smoothing of the uniformly spatially Lipschitz SDE.

Using the transition from $1/4$ and the displacement tails
from the actual initial labels gives on $[1/2,5/2]$
$$
 c\exp(-C d(z)^2)\le r_s(\theta,z)\le C\exp(-c d(z)^2).
 \tag{2}
$$
For the lower bound a fixed ball around each label at time
$1/4$ contains a fixed positive mass by bounded characteristics.
For the upper bound split at displacement $d(z)/2$.

We need a local relative estimate much sharper than the ratio
of the two bounds in (2). Given any $\epsilon>0$ there is an
integer $N$ such that at each center $(\theta,z)$ in $[1,2]$,
writing $D=1+d(z)$ and $r_*=r_s(\theta,z)$,
$$
 \sup_{|\theta'-\theta|\le h^2,\ |z'-z|\le h}r_s(\theta',z')
 \le C_\epsilon r_* \exp(\epsilon D^2),\qquad
 h=c_\epsilon D^{-N}. \tag{3}
$$
The corresponding lower bound with reciprocal factor also holds.

Here are details. For a radius $b$ use both transition laws
from time $\theta-2b^2$ to the center and to any point of
the radius-$b$ cylinder. The upper kernel to that point is
bounded by $C b^{-2}\exp(-c|y-z|^2/b^2)$ and the lower kernel
to the center by $c b^{-2}\exp(-C|y-z|^2/b^2)$.
On $|y-z|\le M D b$ bound the first by the second to a fixed
power $\eta\in(0,1)$ times
$(C b^{-2}\exp(-c'|y-z|^2/b^2))^{1-\eta}$.
Hölder gives a bound $C r_*^\eta S_{MD b}^{1-\eta}$,
where $S_a$ is the supremum on the radius-$a$ cylinder.
Outside that ball the uniform density upper bound costs at
most $C\exp(-c'M^2D^2)$, bounded by $C r_*$ by fixing $M$
large. Choose $M\ge4$. Hence
$$
 S_b/r_*\le C(S_{MD b}/r_*)^{1-\eta}.
$$
Iterate $N$ times from $b=c_0(MD)^{-N}$, with $c_0$ small,
so all cylinders stay in the larger strip. The final logarithmic
ratio costs at most $C D^2$ by (2). This proves the upper
bound since $(1-\eta)^N$ is arbitrarily small. For the lower
bound apply the same upper argument with the neighboring point
as center, allowing centers on a slightly larger strip and
shrinking the radius by a fixed factor. Distances $1+d$ are
comparable there. Choose the initial tolerance correspondingly.

## 2. Arbitrarily high finite joint score moments

For each finite $p_*>1$ the interior estimate on radius-$h$
cylinders reads
$$
 \|\nabla r_s\|_{L^{p_*}(Q_{h/2})}
 \le C_{p_*}h^{4/p_*-1}\sup_{Q_h} r_s .
$$
Here $Q_h$ is the two-dimensional parabolic cylinder. For clarity,
after unit scaling the equation has divergence principal matrix
and bounded lower-order flux coefficient. Freeze the principal
matrix at the spatial center and localize. The space-time
$L^{p_*}$ estimate of the gradient of the heat solution with
divergence forcing follows from the parabolic singular integral
bound. For a time-only elliptic matrix the integrated Gaussian
has second derivative kernel of parabolic size $-4$, spatial
derivatives of size $-5$ and time derivatives in either time
argument bounded a.e. by size $-6$. The $L^2$ estimate follows
by spatial Fourier transform and time convolution majorant
$C|\xi|^2 e^{-c|\xi|^2 h'}$ at elapsed time $h'$. These give
the Calderón-Zygmund bound, with zero kernel for negative
elapsed time. The frozen coefficient error costs at most
$C_{p_*} h$ times the larger-cylinder gradient norm.
For the cutoff terms one can integrate the derivative of the
density against the spatial cutoff by parts, using bounded
spatial derivatives of the matrix. This leaves only density
terms with at most two cutoff derivatives and ordinary or
divergence forcing. On nested unit radii $1/2\le l<L\le1$
the resulting bound is
$C_{p_*}h\|\nabla r_s\|_{L^{p_*}(Q_L)}
 +C_{p_*}(L-l)^{-2}\sup r_s$ in unit variables.
Take $h$ small enough to make the first coefficient less than
$1/8$ and sum on geometrically halved gaps. One may first
regularize the fixed coefficients and pass by weak compactness,
or apply the estimate directly under the positive-strip
regularity. This proves the claimed scaling.

Divide by the infimum from (3). A shell $j\le d(z)<j+1$
in $[1,2]$ can be covered by at most a polynomial in $1+j$
such cylinders, uniformly in $s$, since the number of initial
sites is fixed. It follows for every $p_*<\infty$ and every
$\delta>0$ that
$$
 \int_{1}^{2}\int_{j\le d<j+1}
 |\nabla\log r_s|^{p_*}\,dz\,d\theta
 \le C_{p_*,\delta}\exp(\delta(1+j)^2).
$$
Indeed first choose the tolerance in (3) small enough and
then absorb the polynomial factors.

The competitor also has Gaussian displacement tails, without
a bound on its mean derivative, since its characteristics are
bounded. On each shell use Cauchy-Schwarz under $p_s$ to
extract the square root of the shell mass. Bound the remaining
integral of $p_s|\nabla\log r_s|^{2p_*}$ by the scaled
$L^{3/2}$ bound and the preceding estimate at order $6p_*$.
Choose $\delta$ smaller than the Gaussian tail constant and
sum. The same holds for $r_s$ by (2). In original coordinates,
for every finite $p_*\ge2$,
$$
 \frac1s\int_s^{2s}\iint(p+r)
 |\sqrt t\,\nabla\log r|^{p_*}\le C_{p_*}. \tag{4}
$$
The constants may grow arbitrarily fast with the order.
No exponential moment is inferred.

## 3. Two incompatible powers of entropy

The lower density bound (2), the mixed trace and scaled
$L^{3/2}$ estimate give a sequence $t_j\downarrow0$ with
$E(t_j)\to0$. Indeed on the scaled slab $|\log(p_s/r_s)|^2$
is uniformly integrable in the sense of a bounded integral
against $p_s$: for the positive part use the density power
bound, (2) and the fourth displacement moment. For the negative
part use $u\log^2 u\le C$ on $[0,1]$ against $r_s$.
The ratio tends to one in $p_s$-measure by the space-time
$L^1$ trace, hence the entropy average tends to zero.

Write $K_0$ for the production coefficient of
[signed comparison](SIGNED_MIXED.md), so
$E'\le C\int q H^2 K_0^2$, with $H$ conditional Hellinger
distance. For every fixed integer $m\ge2$,
$$
 \frac1s\int_s^{2s}\int q K_0^{2m}\le C_m .
$$
To check this, $(V-P(V))/\sqrt t$ has all finite slab moments
under both laws by subtracting $V(t,x,y_1)$, matched initial
levels, Lipschitz continuity, bounded displacement moments and
conditional Jensen. The joint score in $K_0$ carries the opposite
scaling by (4). Apply conditional Cauchy-Schwarz to their product
and then Jensen and Hölder in price and time. Thus the product
and the product of their conditional second norms both satisfy
the displayed bound.

As $H^2\le2$ and $\int q H^2\le E$, Hölder implies
$$
 E'\le C_m E^{1-1/m}A_m(t),\qquad
 A_m(t)=(\int q K_0^{2m})^{1/m},\qquad
 \int_0^t A_m\le C_m t .
$$
The last inequality follows by dyadic summation. Integrate for
$(E+\epsilon)^{1/m}$ from the trace sequence and send $\epsilon$
to zero. Hence $E(t)\le C_m t^m$ for **every** fixed integer $m$.

On the other hand the last step of the full target form gives,
for $0<E<1$ and $y=1+\log(1/E)$,
$$
 -y'\le C(1/t+b(t))+Cb(t)t^{1/4} y^{1/4}
$$
by (1), with $b$ integrable. That form and its application use
the joint score only for marginal Fisher integrability on strips
and the initial entropy estimate. The former follows from (4)
by conditional Jensen and the latter has just been replaced.
The spatial form itself is independent of the joint score.
If entropy were positive somewhere, positive-strip propagation
from any zero would make it positive at all earlier times.
Since $y\ge1$, backward Grönwall yields
$y(t)\le C'(1+|\log t|)$, so $E(t)\ge c t^{C'}$ for all
sufficiently small times. Choose one integer $m>C'$ to obtain
a contradiction. The usual fixed-coefficient identification
on positive strips and continuity at zero give path equality.

This proof does not establish (1). In particular large conditional
gradients in rare price regions remain a possible obstruction.
Unbounded and degenerate joint models are not covered. The
argument is analytical, not a Lean certificate.

[An averaged conditional score criterion](AVERAGED_SCORE.md) allows growth in the wings by quantifying the high-order estimates.
