# Inverse moment comparison at an initial price atom

[The full price target extension](FULL_TARGET_WINGS.md) removes the initial separability assumption.

## Scope

Use the bounded elliptic real-factor assumptions of
[the parabolic metric proof](PARABOLIC_METRIC.md) including the
scalar density estimate. Assume the normalized multiplier $V$ is
jointly continuous up to time zero, uniformly bounded above and
below by positive constants, and continuous in $(t,x)$ in the
supremum norm over the factor. Its nonlinear set (where it depends
on $y$) is contained in $[0,T']\times[-K,K]$ with $T'<T$.
At every $x$ where $V(0,x,\cdot)$ is nonconstant assume it is
injective. Use a common point start $(x_0,y_0)$.
Assume (H) with continuous positive scalar density at positive times.
For this result additionally take $a(t,x)=a_0(t)\sigma(x)^2$ on some initial
time interval, with $\sigma$ positive, bounded away from zero and
bounded together with its first two continuous derivatives. After that interval the full target (H) is allowed.

On a relative neighborhood of the compact rectangle assume uniform
second moment tails of one reference conditional factor law $P$,
and uniformly vanishing small-box parabolic mean oscillation of
$N=P(1/V)$, including boxes approaching time zero. Use boxes contained
in positive time. Then the two continuous path laws agree. There is
no smallness constraint on the finite multiplier contrast. The price
atom can lie in the nonlinear region. The scalar VMO and tail
hypotheses are additional, and are not derived from the existence
theorem.

## Conditional test averages up to zero

Fix a point $(0,x_*)$ where the initial profile is injective.
We prove vanishing oscillation of $P(\phi)$ along all shrinking
positive-time boxes converging to this point for every compact smooth
factor test. Interior points are covered by
[the inverse moment compactness argument](INVERSE_MOMENT_COMPACTNESS.md).
Use the time variable $t=\int_0^{t_{\rm old}}a_0(u)/2\,du$
near zero. This change has bounded distortion in both directions,
and
use the price coordinate $\xi=\int_{x_0}^x du/\sigma(u)$.
This bi-Lipschitz change preserves VMO and tightness. Only the
reference test regularity is being studied in these coordinates,
not the final uniqueness energy. In what follows write $x$ for
$\xi$ and $x_0=0$ in this coordinate. The price marginal in the
new clock has generator $\partial_{xx}+b_0\partial_x$ with
$b_0=-(\sigma+\sigma')$ evaluated at the inverse coordinate.
Indeed the calibrated marginal solves the scalar target equation.
For $B_0'=b_0$ its density is
$$
 q(t,x)=(4\pi t)^{-1/2}
 \exp[-x^2/(4t)+(B_0(x)-B_0(0))/2]\,R(t,x),
 \qquad e^{-Ct}\le R(t,x)\le e^{Ct}.
$$
To verify this, change measure from Brownian motion of variance
rate two. Its exponential density has log equal to
$(B_0(X_t)-B_0(0))/2-\int_0^t(b_0'/2+b_0^2/4)(X_s)ds$
by Itô's formula. Bounded drift ensures a true exponential
martingale. Conditioning at the endpoint gives the bounds.
The extra spatial exponential is continuous, strictly positive,
and has ratio tending to one on shrinking boxes. After composition
of the factor test functions and multiplier with the inverse
coordinates, the joint test equation is now
$(qP(\phi))_t=(q\Phi(P)(\phi))_{xx}+\partial_x(q B)+q D$
with bounded remainders for each fixed test, where $\Phi$ uses
the local tilt. Consider boxes of spatial half-width $r$ and time
interval $[t-r^2,t]$ with center price $x$. Bounded changes of
aspect ratio are harmless by enclosure or finite subdivision.

### Central boxes

When $|x-x_0|/\sqrt t$ stays bounded and $r/\sqrt t$ stays bounded
below, remove times below $\eta t$, losing at most a constant times
$\eta$ of the box. On the remainder $q\ge c_\eta/\sqrt t$.
The mean absolute deviation of $P(\phi)$ from $\phi(y_0)$ there
tends to zero by unconditional continuity of the factor at zero,
integrating first against $q$. Send $\eta$ to zero.

### Boxes with nearly constant density

Put $\lambda(t,x)=t/(\sqrt t+|x-x_0|)$.
If $r/\lambda\to0$, scale by $r,r^2$ about the top center and
divide the density by $q(t,x)$. The Gaussian formula gives local
uniform convergence of this ratio to one on the whole past and
future plane. The rescaled equations and compactness proof of the
interior note apply unchanged: only local bounds on the **ratio**
and vanishing of the rescaled lower terms are needed. The limit
inverse moment is constant by VMO, and the same heat argument makes
the entire limiting kernel constant.

### Natural scale in the wings

Suppose $|x-x_0|/\sqrt t\to\infty$ and scale by $\lambda,\lambda^2$.
Along a fixed sign subsequence, with coordinates $(s,z)$, the density
ratio tends locally uniformly to
$$
 Q(s,z)=\exp(s/4-\sigma z/2),\qquad \sigma=\operatorname{sign}(x-x_0).
$$
Indeed $\lambda^2/t\to0$, $(x-x_0)\lambda/t\to\sigma$ and
$(x-x_0)^2\lambda^2/t^2\to1$. The physical distance to time zero
in rescaled units diverges. The primitive compactness argument still
applies since the two limiting scalar prefactors are now both $Q$,
so the covariance identity divides by $Q^2>0$. The frozen multiplier
is $V_*=V(0,x_*,\cdot)$. For the limiting kernel the VMO condition
gives $P(1/V_*)=n$ constant. Thus
$$
 n Q_s=(Q/M)_{zz},\qquad M=P(V_*),\qquad Q_s=Q_{zz}.
$$
For a.e. $s$ the function $Q(1/M-n)$ is affine in $z$.
It tends to zero at the end where $Q$ decays, since $1/M$ is bounded.
It is therefore zero. Equality in the inverse moment inequality forces
$V_*$ to be constant under each section: indeed
$P((V_*-M)^2/V_*)=M^2 n-M=0$.
Injectivity makes the limiting law the same point mass everywhere.
In particular the averages over **centered** natural boxes of the
nonnegative defect
$$
 J=P(V)P(1/V)-1
$$
go to zero uniformly along such sequences. This covers boxes with
$r/\lambda$ bounded above and away from zero as well.

### Boxes larger than the wing scale

It remains to consider $|x-x_0|/\sqrt t\to\infty$ and
$r/\lambda\to\infty$. At every interior point $(u,v)$ of the box,
$|v-x_0|/\sqrt u$ tends uniformly to infinity since $r\le\sqrt t$,
and $\lambda(u,v)\le 2\lambda(t,x)$ eventually. Discard a boundary
strip of parabolic thickness $\delta r$ at relative volume cost
$O(\delta)$. The centered parabolic balls of radius $\lambda(u,v)$
on the remaining set have fivefold enlargements inside the box
eventually. Choose a disjoint subfamily whose fivefold enlargements
cover the remaining set by the metric covering lemma. The preceding
natural-scale estimate applies uniformly to those enlargements,
since a failing sequence would contradict the compactness argument.
Their total volume is at most $5^3$ times the original volume.
Boundedness of $J$ and then $\delta\downarrow0$ give $\fint J\to0$.

By VMO of $N$, pass to a subsequence on which $N$ tends in box
mean to a constant $n$. Select a uniformly random point of each box.
The distribution of its probability kernel is tight by the assumed
uniform tails. Every subsequential limit is supported on probabilities
with inverse moment $n$ and zero defect for $V_*$, by continuity and
boundedness. There is only one such probability by injectivity.
Thus $P(\phi)$ has vanishing box oscillation. The four cases exhaust
all sequences up to subsequences.

## Transition to profiles of small contrast

This step avoids an injectivity assumption where the initial profile
is constant. Write $\Delta=\sup_y V-\inf_y V$, continuous by the
supremum norm assumption. For any fixed $\delta>0$ the preceding
VMO result is uniform near the compact set $\Delta\ge\delta$ in the
rectangle, by the sequential criterion. Localize the test averages
with a smooth cutoff equal to one on this set, supported where
$\Delta>\delta/2$, and extend by even reflection in time at zero.
Reflection preserves VMO by enclosing a crossing box in a positive
box of comparable volume. Use these localized coefficients for the
finite proxy mixture in the parabolic metric proof, assigning any
missing mass to the fallback density.

Here are the parameter choices justifying this localization. Use
the notation $f,h=K_lP,m,s,w=1/s,G=f-ms$ of
[the factor resolvent proof](FACTOR_RESOLVENT.md). Give the proxy
a fixed small fraction $\tau$ of the Cauchy fallback $s_0$ so that
$s\ge\tau s_0$ everywhere. On the active compact set one can make
$\|h-s\|_w$ as small as desired by first choosing $\tau$ small,
then approximating $h$ sufficiently accurately at fixed $l$ in
$L^2((1+y^2)dy)$. Indeed for the mixture before adding the floor,
say $s'$, the cost of the floor itself is at most
$\tau/\sqrt{1-\tau}+\sqrt\tau$ by $s\ge(1-\tau)s'$ and
$s\ge\tau s_0$. Outside the active set but in the nonlinear region
one always has $\|h\|_w\le C\sqrt{l/\tau}$ by the kernel norm and
the uniform second moment. Also
$$
 |m|\le C(\Delta+1/l)\|f\|_w .
$$
Indeed $u=f+\partial_y f/l$ before smoothing, so integrate against
$V$ after subtracting a constant and use $\int f=0$, the bounded
factor derivative and $\|f\|_1\le\|f\|_w$. Thus the price and mixed
errors involving $m(h-s)$ and $m B_l(A_y h)$ or its covariance
counterpart are bounded by
$C(\delta+1/l)(1+\sqrt{l/\tau})\|G\|_w$ there, using the shift
estimate of the factor proof. Where the multiplier is constant in
the factor these terms vanish. Choose $\tau$ small for the strict
gap, then $l$ large and then $\delta$ small. The final proxy
accuracy on the active set is chosen last. No bound on a VMO rate
is required. The regular mixed correction and large price resolvent
parameter are handled after fixing the proxy as in the parabolic
metric argument.

This gives the same energy comparison starting from the common
atom. It identifies the laws at each date. The linear comparison
with the now common denominator identifies the path laws by
cylinder induction. Neither an arbitrary initial factor law nor a
general price-dependent target at the initial edge has been treated
by this argument.
