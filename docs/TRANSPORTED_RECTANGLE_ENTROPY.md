# Cancel the price-wing variance by transporting the entropy reference

In [rectangle entropy](CONDITIONAL_RECTANGLE_ENTROPY.md) the term
$B^2 W$ can be removed. This note gives a different sufficient
criterion, with a one-sided density comparison. It is for the
classical bounded elliptic setting of that note. Retain its base
units, $k,q,f,B,J,I$, coefficient bounds and integration assumptions.
The letter $a$ denotes the price target.

## 1. Use the scalar clock before integration by parts

Write $T_g=Vg/n_g$, $n_g=\int Vg$, $A=aq$, $C=q_u/q$.
Calibration gives $2q_u=A_{ll}+k A_l$. The exact conditional equation is
$$
 2 f_u=\partial_l(a\partial_l T_f)
 +(a_l+2aB+ka)\partial_l T_f+2C(T_f-f)
 +2\rho\partial_z(J_l+BJ)+\partial_z[(s^2 f)_z-2bf].
$$
Indeed expand $(A T_f)_{ll}+k(A T_f)_l$ before subtracting
$2q_u f$. This leaves the entire fast zero-order term explicit.

On the rectangle choose a positive probability profile $h(u,l,z)$
starting from $h_0(l,z)$ and satisfying, separately for each price,
$$
 h_u=C(T_h-h). \tag{1}
$$
For bounded positive $V$ and integrable $|C|$ this equation is
well posed: the map on probability densities is Lipschitz in
$L^1$, and local extension to a neighborhood with $n_h$ bounded
away from zero gives the integral solution. Its mass solves
$m'=C(1-m)$ and the pointwise exponential formula preserves
positivity, so continuation follows. Its ratio to $h_0$ lies
between $\exp(\pm K\int |C|du)$.

Use $L=\log(f/h)$, $H=\int fL$, $U=\int fL^2$ and
$G=\int f|\nabla_{l,z}\log h|^2$. In the derivative of $H$ the
entire clock contribution divided by $C$ is
$$
 \int (T_f-f)L-\int f(V/n_h-1)
 =\int (V/n_f-1)(fL-f+h)
   -\frac{(n_f-n_h)^2}{n_f n_h}. \tag{2}
$$
The second term follows by integrating $(V/n_f-1)(f-h)$
and subtracting $n_f/n_h-1$. The first integrand contains the
nonnegative entropy remainder $fL-f+h$ of integral $H$.
Pinsker bounds the square of the moment difference by $K H$.
Thus the absolute cost is $K|C|H$ even for a decreasing clock.
This cancellation requires no small dispersion and no ratio bound.

## 2. Moving-reference inequality

With any compact price cutoff $\chi$ the equation yields
$$
 \frac{d}{du}\int\chi^2 H+c\int\chi^2 I
 \le K\int\chi^2[1+G+|C|H+(1+B^2)U]+K\int|\chi'|^2 U. \tag{3}
$$
Price integrals are in $l$. In fact $a\partial_l T_f=FZ+O(f)$
in the parent notation. Testing the divergence by $L$ now adds
the price reference score, costing $K(1+\sqrt I)\sqrt G$.
The cutoff term costs $K|\chi\chi'|(1+\sqrt I)\sqrt U$.
The first-order price coefficient costs
$K(1+|B|)(1+\sqrt I)\sqrt U$ before the cutoff factor.
The factor and mixed flux estimates of the parent note apply
verbatim with the new factor score. In particular test $BJ_z$
directly against $L$. Absorb by Young using the same centered
coercivity and insert (2). No spatial derivative of $C$ was used
in (3).

## 3. A criterion using initial entropy and a one-sided envelope

Use $w=\tau^\alpha$, $d=\tau/R^2$, $u_0=1-d$ and the outer
interval $|l|\le8w$ from the parent note. Assume there
$$
 |B|\le K R,\quad |C|\le K R^2,\quad f\le K h,
 \qquad [H(u_0)]\le K d\tau^{-\delta}/w,\quad
 \overline{[G]}\le K\tau^{-\delta}/w. \tag{4}
$$
Brackets denote spatial average, bar denotes time average.
The envelope only needs an upper bound, since on $0<r\le K$,
$r\log^2r\le K'(r\log r-r+1)$ by continuity at zero and one.
Thus $U\le K'H$ and $H\le\log K$. There is no smallness
condition on $U$ at intervening dates.

Take $\chi=\beta^m$ with a standard smooth cutoff equal to one
on the inner interval of radius $4w$, $0\le\beta\le1$ and
$|\beta'|\le K/w$. For integer $m\ge2$, Young gives
$$
 |\chi'|^2\le K_m d^{-1}[\chi^2+(d/w^2)^m].
$$
Consequently for $E=\int\chi^2 H$ the right side of (3) is at most
$$
 K_m E/d + K\int\chi^2(1+G)+K_m w d^{-1}(d/w^2)^m .
$$
Gronwall over length $d$ and integration of the dissipation give
$$
 d^{-1}\int_{u_0}^1\int_{|l|\le4w} I
 \le K_m[\tau^{-\delta}+ w d^{-1}(d/w^2)^m].
$$
The last term is $R^{2-2m}\tau^{\alpha-1+m(1-2\alpha)}$.
Choose $m$ with $\alpha-1+m(1-2\alpha)\ge-\delta$.
This proves the required shrinking Fisher estimate. In particular
(4) suffices with all other hypotheses of the parent uniqueness
argument. The exact one-date and path conclusions use its distinct
energy and fixed-mean steps.

## 4. Checking the reference cost from initial data

For smooth data with $|C_l|\le K R^2$ on the outer rectangle,
(4)'s score test follows from
$[\int h_0|\nabla\log h_0|^2]\le K\tau^{-\delta}/w$
and the envelope. Indeed $\int |C|du+\int|C_l|du\le K$.
Differentiate the exponential formula at fixed price.
The factor score changes by at most $K\int|C|du$.
For $P=\partial_l\log h$, one has
$|(n_h)_l|\le K(1+\int h|P|)$, hence
$$
 \|P(u)\|_{L^2(h_0)}\le\|P(u_0)\|_{L^2(h_0)}
 +K\int_{u_0}^u[|C_l|+|C|(1+\|P\|_{L^2(h_0)})]\,dr
$$
using uniform comparability to $h_0$. Apply Gronwall and $f\le Kh$.
One may likewise test the envelope against $h_0$ up to constants.

This step trades the dispersion penalty for scalar clock control,
a reference approximation at the left endpoint and a one-sided
envelope. Even Gaussian profiles of increasing variance need not
be dominated by their own earlier slice, so taking $h_0=f(u_0)$
is not automatic. The test is not deduced from (H), (L), (C).
No weak chain rule or Lean verification is claimed.
