# A moving entropy weight for arbitrary finite contrast

## Result and remaining cost

Keep the assumptions of [weighted joint flatness](WEIGHTED_JOINT_FLATNESS.md),
including full (H), joint point start, bounded elliptic joint setting,
smooth autonomous multiplier $0<b\le V\le B_1$, strict correlation
gap, first moment spatial bound $Ct^{-\kappa}$ with $\kappa<1/2$,
and the retained global score, trace and strip inputs. In particular
use the uniform primitive derivative bounds of signed comparison.
Delete the additional rank gap (1) of
[signed mean production](SIGNED_MEAN_PRODUCTION.md).

Write $P=p/q,R=r/q$, $m=P[V], n=R[V], \Delta=m-n$,
$G=\nabla\log r$, $S=t|G|^2$, $Z=(V-n)^2$, $N=P+R$,
$H$ for Hellinger distance and $F$ for conditional relative entropy.
Put $E=\int qF$, $y=1+\log(1/E)$ when $0<E<1$.
For any finite contrast and any fixed strict correlation bound,
a sufficient extra condition for trajectory uniqueness is that
$$
 \frac{\int q\Delta^2 N[S]}{Ey} \tag{1}
$$
have vanishing logarithmic average at zero in the nonzero-difference
case. The new point is coercivity without a numerical threshold.
The residual test (1) is not proved automatic.

## 1. Smoothing the center

Use $h=t/\sqrt{1+(x-x_0)^2}$, equivalent to the scale in
[first moment time rigidity](FIRST_MOMENT_TIME_RIGIDITY.md).
Let $\nu$ be a smooth average of $n$ on the forward box
$(t+h^2 u,x+h w)$ with a fixed nonnegative smooth probability
kernel supported in $0<u<1, |w|<1$. Then $b\le\nu\le B_1$.
Writing $\omega$ for the supremum of $|n(s,z)-n(t,x)|$ on this box,
$$
 |\nu-n|+h|\nu_x|+h^2(|\nu_{xx}|+|\nu_t|)\le C\omega .
$$
Indeed differentiate the normalized kernel in physical variables,
subtracting the central constant since the derivatives integrate to
zero. Use $|h_x|+|h_{xx}|\le C h$ and $h_t=h/t$.
For each fixed polynomial window $|x-x_0|\le t^{-M}$ the supremum
of $\omega$ tends to zero in slab measure. Away from the start this
follows from time rigidity and the spatial bound. Near the start
one needs a bound also at later dates in the box. On the last
half of any small duration $s$, the joint kernel has a Gaussian
upper bound uniform after scaling by $\sqrt s$, since the rescaled
spatial covariance Lipschitz bound is $O(s^{1/2-\kappa})$.
Convolving with the midpoint law with Gaussian displacement tails
gives $r(s,x,z)\le C s^{-1}\exp(-c|z-y_0|^2/s)$.
Divide by the scalar Gaussian lower bound and split the factor
integral at $C'(|x-x_0|+\sqrt s)$ to obtain
$|n(s,x)-V(x_0,y_0)|\le C(|x-x_0|+\sqrt s)$.
First shrink the central interval, then use time rigidity outside.
All statements about good dates below use this convergence in measure.

## 2. A shear of the principal functional

Set $A=aV/m$, $c=\rho\eta\sqrt A$, $d=\eta^2$,
$(X,Y)=\nabla\log(p/r)$, $U=X+(c/A)Y$ and $B=\partial_x\log(m/n)$.
For fixed $0<\delta<b$ define
$$
 W=\sqrt{(V-\nu)^2+\delta^2}/V,\qquad
 B_* =P[(V-\nu)U]/m .
$$
This weight is bounded above and separated from zero. The actual
mean derivative satisfies
$$
 |B-B_*|\le C H(1+N[Z|G|^2]^{1/2})
 +C|\Delta|(|n_x|+R[|G|^2]^{1/2})
 +C|\nu-n| H N[|G|^2]^{1/2}. \tag{2}
$$
Indeed start with section 2 of signed mean production.
For $J=(V-n)c/A$ one has
$P[JY]=-(P-R)[J_y+JG_y]$ by factor integration by parts.
The factor derivative is bounded since $m,n$ are constant in that
direction. This gives the first term by Hellinger Cauchy-Schwarz.
Replacing $n$ by $\nu$ in the functional costs
$|\nu-n||P[U]|/m$. Use $PX=-(P-R)G_x$ and the same factor
identity for $c/A$ to get (2). Here $G_x,G_y$ denote components.

In the weighted diffusion norm
$$
 \mathcal Q_W=P[W(AU^2+d(1-\rho^2)Y^2)]
$$
the product $B_*P[WAU]$ has upper quadratic bound
$$
 \frac{m-\nu+\sqrt{P[(V-\nu)^2/(VW)]P[VW]}}{2m}\mathcal Q_W .
$$
This follows by the two-representer inequality of signed mean
production in the $U$ direction. The square root is at most
$P|V-\nu|+\delta$, since both factors are bounded by that number.
Hence the coefficient is at most
$$
 \frac{P[(V-\nu)_+]+\delta/2}{m}
 \le 1-\frac{b-\delta/2}{B_1}.
$$
This uses $P[\min(V,\nu)]\ge b$. There is no contrast or correlation
threshold. The strict correlation gap is still needed to control
both original derivatives by $\mathcal Q_W$.

## 3. Weighted production and derivative errors

Let $f=p/r$, $\Psi(f)=f\log f-f+1$ and
$E_W=\iint r W\Psi(f)$, comparable to $E$.
With $\mathcal L_i$ the two generators the exact derivative is
$$
 2E_W'=2\iint r\Psi(f)(\partial_t+\mathcal L_1)W
 -\int q\mathcal Q_W+
 2\iint r(\mathcal L_1-\mathcal L_2)[W(f-1)] .
$$
This follows by expanding the two forward equations. For clarity
write $D=A-A_2$, $J=c-c_2$. The last term is exactly
$$
 -\iint [rD+\partial_x(rD)] [W f_x+W_x(f-1)]
 -2\iint \partial_x(rJ)[W f_y+W_y(f-1)] .
$$
The strip cutoff assumptions justify these operations, since the
weight derivatives have at most polynomial growth on positive strips.
The two coefficients after division by $r$ including their signs
are respectively $AB$ and $cB$ plus errors bounded by
$C|\Delta|(1+|G|+|n_x|)$. For the terms containing $f_x,f_y$
this gives the principal product $B P[WAU]$.
For the weight derivatives use
$\int |P-R|(1+|G|)\le C H(1+N[|G|^2]^{1/2})$.
Thus those terms are bounded in each section by
$$
 C|\nabla W|_\infty H
 \left(|B|+|\Delta|(1+|n_x|+N[|G|^2]^{1/2})\right)
$$
where the supremum is over factor. Since $|B_*|\le C_\delta
\sqrt{\mathcal Q_W}$, use (2), Young's inequality and the gap.
The construction gives
$|\nabla W|_\infty^2+|(\partial_t+\mathcal L_1)W|_\infty
\le C_\delta(1+\omega/h^2)$ using bounded $\omega$.
Consequently, for $\mathcal I=\iint p(X^2+Y^2)$,
$$
 tE_W'+c_\delta t\mathcal I\le C_\delta\left[
 (t+t^{1-2\kappa})E+
 \int q\{ H^2N[ZS]+\Delta^2 N[S]
 +\omega^2 H^2N[S]+t\omega F/h^2\}\right]. \tag{3}
$$
All constants here may depend on the fixed model bounds and $\delta$.

## 4. Logarithmic comparison

Suppose a difference exists. Then $c/t\le y\le Ct^{-P_0}$ by
[two growth estimates](TWO_GROWTH.md). Use $L$ of weighted flatness
and enlarge it by $1+\log\int q e^{\eta F}$ for small fixed $\eta$,
as in [averaged variance](AVERAGED_VARIANCE.md). Its dyadic averages
remain bounded. Jensen gives
$\int q H^2N[S]\le CE(y+L)$ and
$\int q F t/h^2\le CE(y+L)$.
For the latter use $t/h^2=(1+|x-x_0|^2)/t$,
$1/t\le C y$, and Jensen under $qF/E$ with a small exponential
of $|x-x_0|^2/t$, using Cauchy-Schwarz and the scalar Gaussian tail.

On the exterior of $|x-x_0|\le t^{-M}$ with $2M+1>P_0$,
both integrals restricted to that exterior are at most $CE(1+L)$
for sufficiently small times. For the score use Jensen on the
tail with $H^2\le2$. For the entropy term use Cauchy-Schwarz,
$\int qF^2\le C(1+L)^2$ by exponential tail integration,
and the scalar Gaussian tail for the squared price weight.
Thus the two $\omega$ terms divided by $Ey$ have zero logarithmic
average by section 1 and boundedness of $\omega$.
For the same-draw term apply (2) of weighted flatness with
arbitrarily small tolerance, absorbing the gradient cost on good
dates and using unrestricted Jensen on discarded dates.

Finally $y_W=1+\log(1/E_W)=y+O_\delta(1)$. Divide (3) by
$E_W y_W$ and integrate backwards against $dt/t$. Under (1)
the limsup of $\log y_W/\log(1/t)$ is at most a constant times
the arbitrary same-draw tolerance. Sending it to zero contradicts
$y\ge c/t$. Equality at every date then gives trajectory equality
under the retained strip comparison. The proof does not establish
(1) from the primitive assumptions or address the unbounded and
degenerate families. It has not been verified in Lean.

[Scalar mean residual](SCALAR_MEAN_RESIDUAL.md) localizes the remaining test to high conditional variance.
