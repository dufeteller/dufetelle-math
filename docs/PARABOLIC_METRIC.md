# Undifferentiated reference metrics via a heat commutator

This is an analytical alternative to the [critical proxy](CRITICAL_PROXY.md)
and [past potential](PAST_POTENTIAL.md) arguments.
It removes the Dini condition in the latter application. The remaining
mean oscillation hypotheses are additional to the existence assumptions.
[ParabolicMetric.lean](../LSV/Calibration/Comparison/ParabolicMetric.lean)
checks the Hilbert space commutator identity, norm identity and final
zero-pair theorem. The Fourier, singular integral and PDE arguments
below are outside Lean.

[A one-sided inverse moment test](INVERSE_MOMENT_COMPACTNESS.md) supplies the oscillation assumption on interior regions.

## Statement

Keep the bounded uniformly elliptic real-line coefficient assumptions,
initial data and scalar density estimate of the critical proxy note.
In particular $b,d,V,\rho$ are uniformly Lipschitz in the factor,
$d$ is uniformly Lipschitz in price, $|\rho|\le\kappa<1$, and the
normalized multiplier is bounded above and away from zero.
On the region where $V$ varies in the factor, assume uniform second
moment tails of one reference conditional law. Assume its averages
against smooth compactly supported factor tests admit bounded extensions
to the whole time-price plane with uniformly vanishing small-scale
parabolic mean oscillation. This means

$$
\lim_{r\downarrow0}\sup_{\ell(Q)\le r}
\fint_Q |m-m_Q|=0 .
$$

Here a box of side $\ell$ has time length $\ell^2$ and spatial sides
of length $\ell$, and $m_Q$ denotes the average. No decay at infinity
or condition on large boxes is intended. Only the finite list of
partition tests in the proxy construction is needed. The conclusion
is uniqueness of the calibrated path law against arbitrary weak
competitors with the same data. The proof does not differentiate
the conditional moments or the weight in time or price.

## A Hilbert space identity on the whole time axis

Let $U$ be scalar on space-time with two spatial coordinates, and let
$D_N=(\partial_x,\partial_y,\sqrt N)$ for $N>0$. Suppose $A=D_N U$
and $B$ are square integrable vector fields and
$\partial_t U=-D_N^*B$. With $h=A-B$ we have

$$
(\partial_t-\Delta+N)U=D_N^*h,\qquad
A+B=T_N h,\qquad
T_N=2D_N(\partial_t-\Delta+N)^{-1}D_N^*-I.
$$

By Plancherel this is a real isometry. At spatial frequency $\xi$ put
$e=(i\xi_1,i\xi_2,\sqrt N)$ and $a=|e|^2$. The symbol acts by
$(a-i\tau)/(a+i\tau)$ on the line of $e$ and by $-1$ on its orthogonal
complement. Thus for real bounded scalar multiplication $b_0$,

$$
4\langle b_0 A,B\rangle
=\langle [b_0,T_N]h,T_Nh\rangle,\qquad
\|h\|_2^2=\|A\|_2^2+\|B\|_2^2.
$$

In particular a lower bound $c(\|A\|_2^2+\|B\|_2^2)$ for the pairing,
uniform for all sufficiently large $N$, forces zero fields as soon
as the commutator norm is less than $4c$.

## Why the commutator tends to zero

For bounded $b_0$ with the above vanishing oscillation on the full
time-space boxes, $\|[b_0,T_N]\|_{2\to2}\to0$.
Here are details including uniformity in $N$. Off the origin the
entries of the kernel are constant multiples of spatial derivatives
of order $j=0,1,2$ of the two-dimensional heat kernel times
$1_{t>0}N^{1-j/2}e^{-Nt}$. The identity term commutes. For
$R=\max(\sqrt{|t|},|x|,|y|)$ the bounds for size, first spatial
derivatives and first time derivative are respectively
$C R^{-4},C R^{-5},C R^{-6}$ by Gaussian scaling and boundedness
of $z^k e^{-z}$ for fixed nonnegative $k$. They hold across $t=0$
away from the origin. In particular the difference estimate for
a displacement of parabolic size $r\le R/4$ is $C r R^{-5}$.
The $L^2$ norm is uniformly bounded by the symbol.

For completeness let $b$ be bounded and
$\eta=\sup_Q(\fint_Q|b-b_Q|^6)^{1/6}$ over all boxes.
The uniform commutator bound is $C\eta$. The argument below uses
scalar entries of $T=T_N$.

* Each entry is bounded on $L^{6/5}$ uniformly. Indeed the dyadic
  decomposition of an integrable square-integrable input at height
  $\alpha$ uses maximal boxes with average absolute value exceeding
  $\alpha$, with 16 children per parent. Replace the input there by
  its box averages. The resulting squared norm is at most
  $16\alpha\|f\|_1$. The sum of the $L^1$ norms of the removed
  zero-mean pieces is at most $2\|f\|_1$. Outside fixed large dilates
  of their boxes their images have total $L^1$ norm at most
  $C\|f\|_1$ by the kernel difference bound summed on annuli.
  The dilates have measure at most $C\|f\|_1/\alpha$. Chebyshev and
  the $L^2$ bound give weak type one. Splitting $f$ at height $\alpha$
  and integrating the distribution bounds with weight
  $\alpha^{6/5-1}$ gives the claimed strong estimate.
* On a box $Q$ write the commutator using $b-b_Q$. The mean absolute
  value of $(b-b_Q)Tf$ is bounded by $C\eta M_{3/2}(Tf)$ at every
  point of $Q$, where $M_p f=(M|f|^p)^{1/p}$ and $M$ is the box
  maximal operator. For $T((b-b_Q)f1_{8Q})$ use the preceding
  $L^{6/5}$ bound and $1/(6/5)=1/6+1/(3/2)$ to get
  $C\eta M_{3/2}f$. For the exterior part subtract its value at
  the center. The kernel difference and telescoping means give the
  bound $C\eta M_{3/2}f\sum_{j\ge3}(1+j)2^{-j}$. These computations
  first apply to bounded compact inputs. Hence the dyadic sharp
  maximal function of the commutator is at most
  $C\eta(M_{3/2} f+M_{3/2}(Tf))$.
* The box maximal operator is bounded on $L^{4/3}$ by the usual
  disjoint selection of boxes with fixed dilates covering the set,
  giving weak type one, followed by integration after discarding the
  part of the input below half the threshold. For the dyadic sharp
  estimate take $g\in L^2$. Inside each maximal dyadic box for
  $M_d g>\alpha$ the average of $|g|$ is at most $16\alpha$.
  If that box meets $\{g^\#_d\le\epsilon\alpha\}$, the portion with
  $M_d g>32\alpha$ has relative measure at most $\epsilon/16$
  by the dyadic weak estimate on $g-g_Q$ restricted to the box.
  Summing and integrating in $\alpha$ gives
  $\|g\|_2\le C\|g^\#_d\|_2$ by absorption for small $\epsilon$,
  using dyadic differentiation and $M_d g\in L^2$.
  This proves the asserted commutator bound.

Mollify $b_0$ at parabolic scale $r$. The remainder has $\eta=o(1)$.
For boxes smaller than $r$ use the oscillations of $b_0$ and its
translates. For larger boxes cover by boxes of side $r$ with bounded
total volume relative to the original. On each, the mean absolute
difference from the mollification is controlled by the mean oscillation
on a fixed enlargement by averaging the kernel. Boundedness upgrades
the resulting $L^1$ oscillations to sixth powers. For the fixed smooth
part the commutator has norm $O_r(N^{-1/2}+N^{-1})$ by Young's
inequality, multiplying each heat kernel derivative by the displacement
bound $C_r(|x|+|y|+|t|)$ and integrating. The kernel formula here follows
also by cutting the heat integral at positive lag and passing in $L^2$
by the bounded Fourier symbols. First fix $r$ small, then increase $N$.

## Realization for the calibrated equation

Use the finite factor mixture and one-sided factor smoothing of the
critical proxy proof. Bounded extensions of the finite partition
averages can be projected together onto the closed simplex including
the fallback component, preserving their values on the nonlinear
region. Lipschitz maps preserve vanishing mean oscillation by the
double-average inequality. The proxy density $s$ thus gives a metric
$b_0=w/W$ with $w=1/s$ and $W=1+y^2$. This metric is bounded above and
below by positive constants, globally defined, Lipschitz in $y$, and
has the required vanishing oscillation. Indeed $Ws$ is bounded away
from zero and is a finite sum of products of the time-price coefficients
and bounded Lipschitz functions of $y$. This argument uses no derivative
in $t,x$. The proxy accuracy and the shift bound are unchanged.

Use the notation of the exponentially conjugated price primitive
in [the critical note](CRITICAL_PROXY.md). In particular $v_x=f-\lambda v$,
$G=f-ms$, $J_l=AG+$ small error (here $A$ denotes price variance only
in this paragraph), and $Z_l$ is the smoothed mixed flux. Separate
$Z_0=m z c s/(1+z)$ from $Z_l$ as in the factor resolvent note.
Write

$$
2v_t=\partial_x J_l+\partial_y L+S,\qquad
L=d v_y-R(d_x v_y)+R L_f+2(Z_l-Z_0),\qquad
S=(\lambda+1)J_l+2\partial_y Z_0 .
$$

Only the factor derivative of the smooth correction is taken.
All preliminary estimates in the critical note precede the moving
metric test and apply unchanged. With $u=\sqrt W v$, define

$$
F=\tfrac12\sqrt W(J_l,L),\qquad
g=\tfrac12(\sqrt W S-(\sqrt W)'L).
$$

Then $u_t=\operatorname{div}F+g$ with zero continuous $L^2$ trace at
the start. The section flux estimates and the strict gap give constants
$c_1>0,C_1<\infty$ independent of $N$ such that at almost every date

$$
\int b_0\nabla u\cdot F
\ge c_1(X^2+Y^2)-C_1\|u\|_2^2,\qquad
\|\nabla u\|_2^2+\|F\|_2^2+\|g\|_2^2
\le C_1(X^2+Y^2+\|u\|_2^2).
$$

Here $X,Y$ are the principal price and factor norms from the critical
note. In the first pairing replace $v_x$ by $f-\lambda v$ and use
$\int wfJ_l=\int wGJ_l$. The principal lower bound before the factor
$1/2$ is $X^2+Y^2-2\kappa XY$ up to the small proxy and factor smoothing
errors and $O(1/\lambda)$ terms. The $\lambda v$ and derivative of
$\sqrt W$ terms are lower order by Young's inequality. This is the
reason for moving $Z_0$ into the source before applying the commutator.

On $[0,T]$ set $U=e^{-Nt}u$ and use the Hilbert pair
$A=D_N U$, $B=e^{-Nt}(F,\sqrt N u-g/\sqrt N)$.
The last coordinate of the weighted pairing contributes
$e^{-2Nt}\int b_0(Nu^2-ug)$, which absorbs the lower-order loss and
the cross term by Young's inequality for sufficiently large $N$.
The two displayed bounds imply a uniform positive lower bound by a
constant times $\|A\|^2+\|B\|^2$. Before zero extend by zero.
After $T$ continue $U$ by the damped heat flow from its terminal
trace, with $B=A$ there. Its squared energy is finite by the heat
identity and the pairing stays coercive by the positive lower bound
of $b_0$. Matching traces avoids a time atom. The commutator identity
now forces both fields to vanish. This proves equality of one-time
laws. The cylinder induction of the critical note with fixed denominator
gives equality of the path laws.

## Removing the Dini requirement from the entropy route

Use the local distributional entropy inequality and conditional moment
quotient formulas in [the past potential note](PAST_POTENTIAL.md) under
the same local coefficient, marginal and uniform tail assumptions.
It suffices that $F$ and $aqG/2$ there have vanishing parabolic mean
oscillation on the interior rectangle, locally uniformly around the
nonlinear region. In fact for the second field spatial mean oscillation
averaged over the box suffices. No Dini summability is required.

Indeed test $F_t\le (aqG/2)_{xx}+B_x+C_0-c_0 I$ against a smooth
nonnegative cutoff equal to one on a time-price box $Q$ of side $r$,
supported in $2Q$. From the first two fields subtract their respective
averages on $2Q$. Both derivatives of the cutoff that hit those fields
cost $O(r^{-2})$, and $B$ is bounded. Since $|Q|=r^3$ this gives
$\int_Q I=o(r)$ uniformly. For conditional test averages the quotient
bounds give $m_x,B_m\in L^2$, $m_t=\partial_x B_m+C_m$ with

$$
\int_Q(|m_x|^2+|B_m|^2+|C_m|)=o(r).
$$

Subtract a smooth spatial average on the price interval at each time.
Spatial Poincare bounds the mean absolute difference by
$C r(\fint_Q |m_x|^2)^{1/2}=o(1)$. The time oscillation of that spatial
average is at most
$C r^{-2}\int_Q |B_m|+C r^{-1}\int_Q |C_m|=o(1)$
by the distributional equation. Thus each required average has
vanishing parabolic mean oscillation. Smooth localization inside the
rectangle supplies global extensions. The argument also works directly
from the displayed small-box dissipation condition without an entropy
modulus. Mere finiteness of the integral has not been shown to imply
that condition.
