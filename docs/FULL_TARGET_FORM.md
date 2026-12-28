# A spatial quadratic form for the full scalar target (H)

## Statement and scope

Let $q$ be the log price density from a point, with scalar
variance $a$ bounded above and separated from zero, measurable
in time and uniformly Lipschitz in space. Set
$F=1+(\log(aq))_x$. For each sufficiently small fixed
$\epsilon>0$, there are $c>0$, $C_\epsilon$ and a nonnegative
function $b$ with uniformly bounded $L^4$ norm on each sufficiently
small dyadic slab $[s,2s]$ (ordinary time measure), such that
for a.e. small $t$ and every smooth compactly supported real $f$,
$$
 \int aq F(f^2)_x+c\int q F^2 f^2
 \le \epsilon\int q f_x^2+
 C_\epsilon\int q[t^{-1}+b(t)(1+|x|)^{1/2}]f^2 . \tag{1}
$$
This is a form bound, not a pointwise lower bound on $q_t/q$.
It is consistent with the rapidly pulsing example in
[weak spatial cancellation](WEAK_PRICE_TEST.md).

Under the other hypotheses of [marginal cancellation](PRICE_SCORE_CANCEL.md)
this suffices for comparison with the full price target (H).
In particular keep the bounded uniformly elliptic joint setting,
matched finite initial levels, positive-strip regularity and
cutoffs, the reference joint score assumption and the conditional
reference score bound with backward integral $o(1/t)$ for $K^2$.
These are still additional assumptions. This is an analytical
argument, not a Lean certificate or a proof under (H), (L), (C).

## 1. Uniform local parabolic estimates

Work first with smooth periodic coefficients, periods larger than
four, extended to the line. Time is reset at the left endpoint
of a short interval of length $T\le1$. Write $\|\cdot\|_{p,*}$
for the supremum of space-time $L^p$ norms on that interval
times spatial intervals of length one. The following estimates
are uniform in the period and in time derivatives.

**Heat estimates used below.** For zero initial data and
$h_t-A_0(t)h_{xx}=\partial_x f+g$, with $A_0$ between fixed
positive constants, on the line one has
$$
 \|h_x\|_p\le C_p(\|f\|_p+\sqrt T\|g\|_p),\qquad
 \|h\|_\infty\le C_p T^{(1-3/p)/2}
 (\|f\|_p+\sqrt T\|g\|_p)
$$
for $p>3$. With $f=0$ one also has
$\|h_{xx}\|_p\le C_p\|g\|_p$ and
$\|h_x\|_\infty\le C_p T^{(1-3/p)/2}\|g\|_p$.
Here the norms are over the full line and time interval.
Change time by the integral of $A_0$. The second heat derivative
estimate is the classical parabolic Calderón-Zygmund inequality:
the causal second derivative of the Gaussian kernel has parabolic
size of degree $-3$, spatial and temporal derivative bounds of
degrees $-4,-5$ away from the origin, and the convolution has
bounded Fourier multiplier $-\xi^2/(i\tau+\xi^2)$. These give
the singular integral bound with space-time scaling $(x,t)\mapsto
(rx,r^2t)$, extending sources by zero. The other estimates follow
by Young or Hölder on the Gaussian and its first derivative.
A bounded family of sources in $L^p$ also gives uniform continuity
of $h$ in space and time by translation continuity of the truncated
kernels in $L^{p/(p-1)}$ in the changed clock. This modulus is
uniform for clocks with the same ellipticity bounds.

**Divergence estimate.** Suppose $A$ is uniformly elliptic with
a common spatial continuity modulus, $\|B\|_{p,*}\le C_0$, and
$m_t=(A m_x+B m)_x$ from one. For sufficiently small $T$,
$$
 1/2\le m\le2,\qquad \|m_x\|_{p,*}\le C,
$$
and $m$ has a common spatial modulus. Indeed put $h=m-1$ and
freeze $A_0(t)=A(t,x_*)$ on a spatial interval of radius $2r$
around any center. Let $\chi$ be a cutoff supported there and
one on the interval of radius $r$. With $D=(A-A_0)h_x+B m$,
the localized sources for $\chi h$ are
$$
 f=\chi D-2A_0\chi' h,\qquad g=A_0\chi''h-\chi'D .
$$
Use as unknown $X$ the supremum of the gradient norms on
radius-$r$ intervals. A radius-$2r$ interval costs a fixed
multiple of $X$ independent of $r$. Hence, with $Y=\|h\|_\infty$
and $\omega$ the common modulus, the two heat estimates give
$$
 X+T^{-(1-3/p)/2}Y
 \le C_p\,\omega(2r)X+C_{p,r,C_0}(1+Y)
$$
for $\sqrt T\le r$, enlarging constants for the fixed covering.
First choose $r<1/4$ small enough to absorb the gradient term,
then $T$ small to absorb $Y$ and obtain $Y\le1/2$.
A finite covering gives the unit-interval bound. Apply the
kernel continuity observation to the same localized sources.

**Nondivergence estimate.** If $w_t-Aw_{xx}=S$ from zero,
$\|S\|_{p,*}\le C_0$ and $A$ has the same type of modulus,
then $\|w_x\|_\infty+\|w\|_\infty\to0$ uniformly with $T$.
Indeed localize as above with only the source
$\chi[(A-A_0)w_{xx}+S]-A_0(2\chi'w_x+\chi''w)$.
Use the second derivative estimate and both supremum estimates,
now with the supremum of local norms of $w_{xx}$ as $X$.
The same two absorptions apply. All bounds are first a priori
bounds on smooth problems, so no regularity of an unknown weak
solution is being assumed to start an absorption.

## 2. Adjoint construction with integrable derivatives

On $[s/2,2s]$ repeat the three constructions of
[adjoint curvature](ADJOINT_CURVATURE.md) with $p=32$ instead
of a Dini bound. For clarity write $A=a/2$.

* The density $m$ from one has divergence drift $A_x+A$.
  Thus $m_x$ is bounded in the local norm and $1/2\le m\le2$.
* Put $D=2A_x+A+2A m_x/m$ and solve
  $\chi_t=A\chi_{xx}+D\chi_x$ from $\chi=x$.
  Then $j=\chi_x$ solves the divergence equation from one
  with drift $D$. Thus $1/2\le j\le2$, $\|j_x\|_{32,*}\le C$
  and $j$ has a common spatial modulus. Also $\chi-x$ is
  uniformly bounded: $\chi_t=A j_x+D j$ is locally bounded
  in $L^{32}$, so integrate in time and average over each unit
  spatial interval, then use the bound on $j$.
* In coordinate $z=\chi(t,x)$, $q/m=u(t,z)$ satisfies
  $u_t=\mathcal A u_{zz}$ with $\mathcal A(t,\chi)=Aj^2$.
  This coefficient has a common spatial modulus and
  $\mathcal A_z=A_xj+2Aj_x$ is bounded in the local $L^{32}$
  norm since the coordinate changes have bounded Jacobians
  and displacement. Solve $m_{0,t}=(\mathcal A m_0)_{zz}$
  from one. Its divergence drift is $\mathcal A_z$, giving
  $1/2\le m_0\le2$ and $\|(m_0)_z\|_{32,*}\le C$.

In particular $D_0=(\mathcal A m_0)_z/m_0$ is locally controlled
in the same norm. All time lengths needed here can be chosen
successively, using only the preceding uniform estimates.

## 3. Correcting the curvature barrier

Put $P=(\log u)_z$, $R=u_{zz}/(m_0u)$,
$H=R-\delta P^2$ with $\delta=1/4$, and
$\mathcal P=\partial_t-\mathcal A\partial_{zz}
 -(2\mathcal A P+2D_0)\partial_z$.
The exact adjoint calculation gives, on $H\le0$,
$$
 \mathcal P H\ge c(H^2+P^4)-C(|D_0|^4+|\mathcal A_z|^4).
$$
Indeed $P_z=m_0H-(1-\delta m_0)P^2$ and the positive term
$2\delta\mathcal A P_z^2$ absorbs the errors bounded by
$C(|D_0|+|\mathcal A_z|)(|H|+P^2)^{3/2}$ by Young.
The negative forcing need not be pointwise bounded. Solve
$$
 w_t-\mathcal A w_{zz}=C_1(1+|D_0|^4+|\mathcal A_z|^4)
$$
from zero. Choose $C_1$ sufficiently large in terms of the
last inequality. The nondivergence estimate with $p=8$ gives
$0\le w\le1$ and $|w_z|\le1$ on short enough slabs, by the
maximum principle and the uniform local source bound.
Thus where $H+w\le0$,
$$
 \mathcal P(H+w)\ge c'(H+w)^2 .
$$
Here $C(|P|+|D_0|)|w_z|$ is paid by a fraction of $P^4$ and
the positive forcing. Compare on the circle with
$-K/(t-s/2)$ for large $K$. At a first contact from above
the drift term vanishes on the difference. It follows that
$H\ge-C/s$ on $[s,2s]$.

With $G=(\log(q/m))_x=jP$ this yields
$$
 G_x\ge-(1-\theta)G^2-C/s-C j_x^2,\qquad
 |F-G|\le C(1+|m_x|)
$$
for fixed $\theta>0$, by Young on $j_xP$.

## 4. A form estimate stable under weak limits

Write $V=1+j_x^2+m_x^2$, which has bounded local space-time
$L^8$ norm. For compactly supported smooth $f$, integrate
$\int aqG(f^2)_x$ by parts, using $(aq)_x=aq(F-1)$.
The preceding lower derivative bound leaves a negative multiple
of $\int q G^2 f^2$ after absorbing $G(1-F+G)$ by Young.
Estimate the other term $\int aq(F-G)(f^2)_x$ by Young.
Since $F^2\le2G^2+C V$, this proves
$$
 \int aqF(f^2)_x+c\int q F^2 f^2
 \le (\epsilon/2)\int q f_x^2+
 C_\epsilon\int q(s^{-1}+V)f^2 .
$$
Define $B(t)=\int_{\mathbb R}(1+|x|)^{-2}V^8\,dx$ on the
periodic extension. Its integral on the slab is uniformly bounded.
On each unit interval $I$ centered at a half integer $k$,
$\int_I V\le C(1+|k|)^{1/4} B(t)^{1/8}$.
With $h=\sqrt q f$ use
$\sup_I h^2\le\int_I h^2+2\|h\|_{2,I}\|h_x\|_{2,I}$.
Multiplying by the bound on $\int_I V$, applying Young, then
summing gives for any $\eta>0$
$$
 \int Vh^2\le\eta\int h_x^2+
 C_\eta\int [1+B(t)^{1/4}(1+|x|)^{1/2}]h^2 .
$$
Since $q_x/q=F-1-a_x/a$, take $\eta$ sufficiently small
depending on $\epsilon$ and absorb into the favorable left
term and the remaining derivative allowance. This proves (1)
on the smooth problems with $b=B^{1/4}$, reducing $c$ once.
Integrals involving $f$ on a circle are taken in an interior
copy containing its support.

Use the large-period approximations of
[scalar curvature](SCALAR_CURVATURE.md) on each slab, using
only uniform spatial Lipschitz bounds, and the actual scalar
law at the beginning of that slab. They converge weakly at
each date by the localized SDE estimate there. Pass to a
subsequence with $b$ weakly convergent in $L^4$.
For time-integrated tests the multiplier paired with $b$,
$\int q(1+|x|)^{1/2}f^2$, converges strongly in $L^{4/3}$
by bounded convergence. The first term on the left passes
by moving the derivative of $aq$ onto the smooth test.
For the square term use the supremum of
$\int q[2a(f^2g-(f^2g)_x)-f^2g^2]$ over smooth compactly
supported $g$, with nonnegative smooth time weights. This
is the square dual formula. Coefficient convergence in time
$L^1$ uniformly on spatial compacts suffices throughout, by
approximating the limiting coefficient in this norm and using
unit mass. This gives (1) at a.e. time by a countable dense
test family. Use disjoint dyadic slabs to choose $b$.
On positive strips the retained regularity and marginal Fisher
integrability permit extension to compactly supported Lipschitz
tests by approximation.

## 5. Closing the scalar part of comparison

Use the notation of marginal cancellation and put
$f=\sqrt{\Phi(z)}$ for $z=m_1/m_2$. With bounded contrast
$f^2\le C H_{\rm Hel}^2\le C$ and
$\int q f^2\le C E$. The score normalization there gives
$\int q f_x^2\le C(\int q\mathcal D^2+K^2 E)$.
Apply (1) with cutoffs then remove them, using finite marginal
Fisher integral and the strip assumptions. Choose $\epsilon$
small enough to absorb the derivative cost. The other price
terms still cost a small fraction of $\int q F^2 f^2$ plus
$C K^2 E$. Consequently
$$
 E'\le C(K^2+1/t)E+C b(t)\int q(1+|x|)^{1/2}f^2 .
$$
If the entropy is positive somewhere, the trace and the first
quadratic estimate of [two growth estimates](TWO_GROWTH.md)
give $0<E<1$ and $y=1+\log(1/E)\ge c_0/t$ near zero.
By Gaussian price tails from bounded characteristics, split at
$|x-x_0|=C\sqrt{ty}$ with sufficiently large fixed $C$.
The inner contribution to the last integral is at most
$C E(1+(ty)^{1/4})$, and the outer one is at most $C E$
by Cauchy-Schwarz, boundedness of $f$ and the tail probability.
It follows that
$$
 -y'\le C(K^2+1/t+b)+C b\,t^{1/4}y^{1/4}.
$$
The uniform slab $L^4$ bound gives $b\in L^1$ near zero by
dyadic summation. Since $y\ge1$, replace $y^{1/4}$ by $y$
and use backward Grönwall. The exponential factor is bounded
and the additive integral is $o(1/t)$, contradicting $y\ge c_0/t$.
The one-time equality and subsequent trajectory comparison
follow under the stated assumptions.

## Limits

This removes the extra scalar target restriction in this
conditional argument. It does not derive the reference score
or strip assumptions from (H), (L), (C), and it does not extend
the entropy comparison to the unbounded or degenerate families.

[Finite score moments](FINITE_SCORE_TRACE.md) replace the joint exponential test by a conditional second moment at the scale 1/t and a local density argument.
