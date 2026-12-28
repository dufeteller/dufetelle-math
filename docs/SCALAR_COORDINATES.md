# Reducing the scalar curvature condition to two spatial derivatives

## Result

Assume (H) and suppose additionally that $a$ has uniformly
bounded first and second spatial derivatives with a common
spatial modulus $\omega$ for $a_{xx}$ satisfying
$$
 \int_0^1 (1+|\log r|)\omega(r)\,\frac{dr}{r}<\infty .
 \tag{1}
$$
In particular uniform spatial $C^{2,\alpha}$ for any $\alpha>0$
suffices. There is no time regularity assumption. For small
positive times the scalar density satisfies in distributions
$$
 2q_t\ge c\frac{[(aq)_x+aq]^2}{q}-Cq/t . \tag{2}
$$
This replaces the bounds on third and fourth derivatives in
[scalar curvature](SCALAR_CURVATURE.md) for this class. Unlike
that note we do not allow growth of the second derivative near
zero here. With the remaining bounded joint model, strip, trace
and score assumptions of [marginal cancellation](PRICE_SCORE_CANCEL.md)
one obtains the same one-time and trajectory comparison.

## A spatial smoothing estimate uniform in time regularization

Work first with smooth periodic coefficients on a circle of
length at least four, extended periodically to the line.
Consider
$$
 f_t=A f_{xx}+B f_x+C_0 f,\qquad f(0,x)=1,
$$
where $A$ is uniformly positive bounded and spatially Lipschitz,
$B,C_0$ are bounded with a common spatial Dini modulus $\nu$.
Then on a short interval depending only on these bounds,
$f$ stays between two strictly positive constants and
$f_x,f_{xx}$ are uniformly bounded. Moreover if $\nu$ satisfies
(1), $f_{xx}$ has a uniform spatial Dini modulus. The constants
do not involve time derivatives or the circle length.

Here are details. Extend $\nu$ to a bounded nondecreasing
modulus at large distances, enlarging it if necessary. The
maximum principle bounds $f$ between $\exp(\pm\|C_0\|_\infty t)$.
Let $M$ be the supremum of $|f_{xx}|$ through a short time $T$,
finite for each smooth problem. First differences give
$\sup |f_x|\le C(1+M)$. Freeze $A$ in space at a fixed point
$x$ and use the time-dependent Gaussian propagator of
$A(s,x)\partial_{yy}$ with source
$$
 [(A(s,y)-A(s,x))f_{yy}+B f_y+C_0 f](s,y).
$$
Differentiate twice in the evaluation variable **before**
setting it equal to the frozen point. The initial constant
drops out. After subtracting the source value at $x$, the
source is bounded by $C(1+M)(|y-x|+\nu(|y-x|))$.
Gaussian derivative bounds at elapsed time $r$ therefore give
$$
 M\le C(1+M)\int_0^T
   [\sqrt r+\nu(\sqrt r)+e^{-c/r}]\,\frac{dr}{r}.
$$
For the modulus estimate under the Gaussian one can use
subdivision into segments of length $\sqrt r$ on the periodic
extension. Take the actual supremum modulus of the coefficient
differences so this subdivision applies. Choosing $T$ small
absorbs $M$.

For two frozen points separated by $h<1/2$, the parts with
$r<h$ are each bounded by the same integral up to $h$ with
$M$ now bounded. On $r\ge h$ compare the unsubtracted formulas.
The sources at the same integration point differ only through
the frozen coefficient, by $O(h)$. The second derivative
kernels differ in $L^1$ by at most
$C(h r^{-3/2}+h r^{-1})$: their centers differ by $h$ and
their variances by $O(hr)$. The sources are uniformly bounded.
Thus a modulus for $f_{xx}$ is bounded by
$$
 C\left[\sqrt h+h|\log h|+
 \int_0^h(\sqrt r+\nu(\sqrt r)+e^{-c/r})\,\frac{dr}{r}\right].
$$
Integration against $dh/h$ and Fubini prove the asserted Dini
property under (1).

## Two changes of unknown

Write $A=a/2$, $B=2A_x+A$, $C_0=A_{xx}+A_x$. On a slab
starting at time $s/2$, let $m$ solve the scalar density equation
$m_t=A m_{xx}+B m_x+C_0 m$ with constant initial value one.
The preceding estimate applies with the clock reset at $s/2$.
The ratio $v=q/m$ solves
$$
 v_t=A v_{xx}+D v_x,\qquad D=B+2A m_x/m .
$$
Now $D$ and $D_x$ are bounded and $D_x$ has a uniform Dini
modulus. Let $\chi$ solve $\chi_t=A\chi_{xx}+D\chi_x$ with
initial condition $\chi=x$ on the line, so $\chi-x$ is periodic.
Its derivative $j=\chi_x$ solves
$$
 j_t=A j_{xx}+(A_x+D)j_x+D_xj,\qquad j(s/2,x)=1 .
$$
Apply the smoothing estimate a second time, requiring only
the Dini conclusion of its first application. Hence $j$ is
bounded above and away from zero and $j_x,j_{xx}$ are bounded.
All bounds are uniform on $[s/2,2s]$ for sufficiently small $s$.

Writing $v(t,x)=u(t,\chi(t,x))$ gives precisely
$$
 u_t=\widetilde A u_{zz},\qquad
 \widetilde A(t,\chi(t,x))=A(t,x)j(t,x)^2 .
$$
The new leading coefficient is uniformly elliptic with two
bounded spatial derivatives by $\partial_z=j^{-1}\partial_x$.
No derivative of $a$ in time occurs.

## Curvature and return to price coordinates

For the pure second-order equation the calculation of
[scalar curvature](SCALAR_CURVATURE.md) with both lower-order
coefficients zero uses only $\widetilde A_z,\widetilde A_{zz}$.
In detail set $p=(\log u)_z$, $r=p_z$, $H=r+p^2/2$.
For the operator $\partial_t-\widetilde A\partial_{zz}
-(2\widetilde A p+2\widetilde A_z)\partial_z$ the image of $H$
is
$$
 \widetilde A r^2+(3\widetilde A_z p+\widetilde A_{zz})r
 +\widetilde A_z p^3+\widetilde A_{zz}p^2 .
$$
On $H\le0$, $p^2\le2|r|$ so this is at least $cH^2-C$.
The singular lower barrier at $s/2$ yields
$u_{zz}/u\ge p^2/2-C/s$ on $[s,2s]$.

Since $q=m u(t,\chi)$,
$$
 \frac{q_{xx}}q=\frac{m_{xx}}m+
 (2j m_x/m+j_x)p+j^2 u_{zz}/u,\qquad
 q_x/q=m_x/m+jp .
$$
Young gives $q_{xx}/q\ge c(q_x/q)^2-C/s$. Substituting
in the scalar forward equation with bounded $B,C_0$ proves (2)
on the slab.

For the original line and measurable time use the periodic
approximation, lifted SDE convergence and square dual passage
of scalar curvature. In particular use nonnegative smooth
kernels after reflection in time on the slab. The blend with a
constant near the ends of the large period preserves the modulus
in (1) up to $C(\omega(h)+h)$ by taking cutoffs with uniformly
bounded derivatives through order three. Both changes of unknown
are performed only on the smooth approximations. The inequality
passed to the limit is (2) in the original coordinates.
Overlapping slabs cover all sufficiently small times.

The remaining entropy proof uses the logarithmic backward cost
of $1/t$. Neither the additional spatial regularity in (1)
nor the hypotheses on the two joint densities have been
deduced from (H), (L), (C). This is an analytical argument,
not a Lean certificate.

[Adjoint curvature correction](ADJOINT_CURVATURE.md) gives the weak spatial test under a logarithmic Dini condition on the first derivative alone.
