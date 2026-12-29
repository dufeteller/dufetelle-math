# A direct frozen profile without a finite basis

Keep the joint point, full target (H), bounded elliptic, strict
correlation, bounded drift, spatial primitive, global exponential
score, trace, kernel and strip comparison inputs of
[two moment localization](TWO_MOMENT_LOCALIZATION.md).
In particular the multiplier is bounded and uniformly positive.
Write
$$
 V=b(t,x)+\lambda(t,x)U(t,x,y)
$$
with bounded spatially uniformly Lipschitz data, measurable in
time, and $\lambda$ bounded below by a positive constant.
One may simply take $U=V$, $b=0$, $\lambda=1$.
No finite span of functions of the factor is required.

Assume $\operatorname{Lip}_x n\le Ct^{-\kappa}$ for $n=R[V]$,
$0\le\kappa<1/2$. Put $v=\operatorname{Var}_R V$.
On shrinking dyadic time slabs assume convergence to zero in
measure of both
$$
 \sup_{0<r\le t^2}\frac1r\int_t^{t+r}
 \|U(s)-U(t)\|_\infty\,ds,\qquad
 \sup_{|x-z|\le t}|v(t,x)-v(t,z)|.
$$
The norm is over the two spatial variables. The first condition
follows from the integrated translation test in section 1 of
[rotating directions](ROTATING_FACTOR_DIRECTIONS.md) applied to $U$.
The second requires no derivative of the second moment, even on
good dates. There is no temporal condition on $b,\lambda$ beyond
the background assumptions.

Then equality of the joint laws at each date holds, followed by
trajectory equality by the retained strip comparison. No numerical
growth threshold on the entropy logarithm is required.

## Proof of the scalar midpoint step

Take a sequence of good dates and centers with $v(t,x)\ge d>0$.
Both displayed errors tend to zero along the sequence. Use
$h=t/(1+|x-x_0|)$, $Q_r$ and $M_\phi(r)=\int Q_r\phi$
as in two moment localization, with physical date $s=t+h^2r$.
The initial spatial oscillation condition extends to every fixed
multiple of $t$ by subdivision. Thus both initial conditional
moments of $U$ are constant up to $o(1)$ on each scaled compact:
the mean $f=(n-b)/\lambda$ has the stipulated spatial bound and
the variance is $v/\lambda^2$. Write $f_0,j_0$ for the initial
central first and second moments.

Freeze $G=U(t,\cdot,\cdot)$ once. Denote by $T_i(\phi,r)$ the
integral of $\phi Q_r$ times the date-$s$ conditional expectation
of $G^i$ in scaled coordinates. For $i=1,2$,
$$
 T_i(\phi,r)=T_i(\phi,0)+O_\phi(r)+o(1),\qquad 0\le r\le1 .
$$
Indeed mollify $G^i$ at spatial radius $h$. The price second
derivative on the compact test costs a bounded amount per scaled
unit by the scalar convolution bounds. Terms with derivatives on
the mollification cost $O_\phi(h)$ per unit and removing it costs
$O_\phi(h)$ at the endpoints. This calculation concerns integrated
moments only. In particular no spatial bound on the second moment
at later dates is used.

Retain the leading term for $i=1$. Put $a_r,b_r,\lambda_r,n_r$
for the current coefficients at the central price. The scalar
equation gives $M_{\phi''}(r)=M_{\phi''}(0)+O_\phi(r)$.
For each fixed $0<u<1/2$ and $u\le z\le 2u$ we obtain
$$
 T_1(\phi,z)-T_1(\phi,0)=
 \tfrac12 M_{\phi''}(0)\int_0^z
 \frac{a_r}{n_r}(b_r f_0+\lambda_r j_0)\,dr
 +O_\phi(u^2)+o(1).
$$
In fact replacing the current $U$ in the generator by $G$ costs
at most a constant times the integral of
$D(r)=\|U(t+h^2r)-U(t)\|_\infty$ over $[0,2u]$, which is $o(u)$.
Freeze the other coefficients only in space using $ht^{-\kappa}=o(1)$,
then apply the two integrated bounds with test $\phi''$.

Choose a single $z\in[u,2u]$ with $D(z)=o(1)$, possible by
the same average estimate. Avoid null exceptional dates. At this
endpoint $T_1(\phi,z)=f_z M_\phi(z)+o(1)$ by spatial regularity
of the current mean. For a nonnegative test of positive limiting
mass the integrated first moment estimate gives
$f_z-f_0=O(u)+o(1)$. Subtract $f_z$ times the scalar increment.
Since $n_r=b_r+\lambda_r f_r$, the result is
$$
 (f_z-f_0)M_\phi(0)=
 \tfrac12 M_{\phi''}(0)(j_0-f_0^2)
 \int_0^z a_r\lambda_r/n_r\,dr+O_\phi(u^2)+o(1).
$$
To see the replacement of $f_r$ here, use the same positive
test at every intermediate date. It gives
$|f_r-f_0|\le C(r+D(r))+o(1)$ by the integrated first moment
bound and the positive lower bound on its scalar test mass.
Integration therefore costs $O(u^2)+o(1)$.

Eliminate the common left coefficient with the positive test.
The variance factor is at least $d/\|\lambda\|_\infty^2$ and the
integral is at least $cu$. Divide by their product, first sending
the sequence index to infinity for **fixed** $u$, then $u$ to zero.
Thus no rate relative to $u$ is required of the endpoint error.
The limiting scalar profile solves $Q''=c_*Q$ in distributions
and is positive and monotone, hence exponential or constant.

## Entropy closure

Select good dates with both errors vanishing outside a vanishing
slab fraction. The spatial convolution cutoff at radius $t$ of
section 3 of rotating directions is used only on these dates.
Its normalized derivative cost is $o_d(1)$ since $Y\ge c/t$.
On discarded dates the unrestricted Jensen bound suffices.
The midpoint conclusion above supplies precisely the input to
sections 2–4 of two moment localization, including the enlarged
high-variance cells. This proves the two stated conclusions.

For a genuinely infinite-dimensional coefficient example take
$U(t,x,y)=2+\tfrac14\sin(y+\sin(t)y/(1+|y|))$ on positive times.
The temporal supremum increment is at most $|s-t|/4$ and the
spatial Lipschitz bound is uniform. For distinct positive values
of $\sin t$, linear independence of any finite selection follows
by evaluating at $y=2\pi k$, letting $k$ vary through positive
integers, and analytically continuing the resulting combination
of $2+\sin((\sin t)z)/4$ from $z=2\pi k/(1+2\pi k)$ accumulating
at 1. Odd derivatives at zero give a Vandermonde system in the
squared frequencies. This checks only the coefficient example,
not the reference law assumptions. No Lean verification is claimed.
