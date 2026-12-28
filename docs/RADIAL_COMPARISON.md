# Point-start comparison with a degenerate positive factor

This extends the [direct cumulative argument](POINT_CUMULATIVE.md)
to a class of square-root diffusions. It is a theorem for the calibrated
equation itself, conditional on existence. It retains a bounded
normalized price multiplier. In particular it does not cover $V=Y$.

The [critical-weight argument](CRITICAL_WEIGHT.md) addresses an unbounded price multiplier under a separate conditional tail hypothesis and zero covariance.

## Coefficients and conclusion

Use the log price, target (H) and correlation convention of the direct
argument. Write $r=\sqrt y$. For a nonnegative continuous factor use
$$
 dY=(s^2+2k+2r b_0)\,dt+2rs\,dB,
$$
where functions are evaluated at $(t,X,r)$, except $k=k(t,X)$.
All time dependence may be Borel. Assume

* $s$ is bounded above and bounded away from zero and uniformly
  Lipschitz in price and radius. The function $k$ is bounded above
  and below by positive constants and uniformly Lipschitz in price.
* $b_0$ is uniformly Lipschitz in price and radius and
  $|b_0|\le C(1+r)$. The correlation is uniformly Lipschitz in
  radius and bounded in modulus by $\kappa<1$.
* In the radius variable use either multiplier class of the direct
  argument, with the following replacement of its coordinate condition.
  The increasing coordinate maps $(0,\infty)$ onto $(1,D)$ for $W$,
  or $(0,1)$ for $\psi$. Its weight $w=(\log W)'$ or $w=\psi'$
  is comparable to $(1+r)^{-2}$ with $|w'|/w\le C/(1+r)$.
  For example take $\psi=r/(1+r)$ and $W=D^\psi$, $1<D\le42$.
  Values at zero may be assigned by continuity.

For two calibrated solutions with $X_0=x_0$ and the same law of
$Y_0$ with finite first moment, the joint laws agree at every date
and the path laws agree. An initial factor atom at zero is allowed.

As an example for factor drift $\kappa_0(\theta-y)$ and diffusion
$\sigma\sqrt y$ take $s=\sigma/2$, $k=(\kappa_0\theta-s^2)/2$,
$b_0=-\kappa_0 r/2$. For positive parameters this requires
$2\kappa_0\theta/\sigma^2>1/2$. This threshold concerns the factor
with the above bounded multipliers, not Heston's unbounded variance.

## Desingularization and the boundary trace

Linear growth in $Y$ gives a uniform first moment by stopping and
Gronwall. Apply Ito's formula to $\sqrt{Y+e}$ for $e>0$. Its drift is
$$
 \frac{k+r b_0}{\sqrt{r^2+e}}+
 \frac{e s^2}{2(r^2+e)^{3/2}} .
$$
The martingale coefficient is $rs/\sqrt{r^2+e}$. Expectations and
the positive lower bound on $k$ give a uniform bound on the expected
time integral of $1/\sqrt{Y+e}$ for $0<e\le1$. Monotone convergence
gives $E\int_0^T dt/r_t<\infty$ and zero time spent at zero.
The last drift term tends to zero in integrated mean by domination
by $C/r$ almost everywhere. The martingales converge by the square
isometry and maximal inequality. Thus the radius solves
$$
 dr=(k/r+b_0)\,dt+s\,dB
$$
without an extra boundary measure. No assumption of nonattainment
of zero was used.

Tanaka's argument with independent copies in the direct note still
applies because the radial drift is integrable in expected absolute
value and the radial bracket is uniformly positive. Thus the radius
and price marginals have space-time square integrable densities.
Take the same cumulative difference $F$ in radius and $U=RF$
where $R=(\partial_x+\lambda)^{-1}$ in price. Extend the measures
by zero on the negative half-line before taking cumulatives.
Then $U_r$ is in unweighted space-time $L^2$ by disintegration in
radius and $U$ is locally Sobolev across zero, identically zero to
the left. In particular the trace at zero vanishes for almost every
time and price, including in the later linear comparison.
The elementary Hardy bound
$$
 \int_0^\infty w U^2/r^2\le C\int_0^\infty w(U_r^2+U^2)
$$
follows by the unweighted inequality on $(0,1)$ with zero left trace
and the bounded weight ratio there. For the unweighted inequality
integrate $U^2/r^2$ by parts, drop the nonpositive upper endpoint,
and use Cauchy-Schwarz, with $U(r)^2/r\to0$ at zero.

## Energy and correction at the endpoint

Work in the weighted first-order space of the direct note with
zero radial trace. All equations first hold on the open half-line.
Smooth compact tests are dense in this space by cutoff and the
Hardy bound. In the resolvent equation put $d=s^2$. The new drift
terms in $2U_t$ are exactly
$$
 -2 k U_r/r+2R(k_x U_r)/r-2b_0 U_r+2R((b_0)_x U_r).
$$
The product rule follows locally away from zero as in the direct
argument. Both inverse-radius terms act in the dual by Hardy and
the price convolution bound. The linear growth term is in weighted
$L^2$ since $w(1+r)^2$ is bounded and $U_r$ is in unweighted $L^2$.
All statements about the initial trace in the direct note consequently
carry over in this zero-boundary space.

The constant rank-one correction in the affine-profile metric need
not map this space to itself. Replace it by
$$
 B_\phi f=f-\epsilon\phi\langle \phi,f\rangle_w
$$
with smooth compactly supported $\phi$ on the open half-line,
$0\le\phi\le1$, close to one in $L^2(w)$. The operator error is
at most $\epsilon(\|1\|_w+\|\phi\|_w)\|1-\phi\|_w$.
Since the price operator has uniformly bounded norm, choose this
error small enough to preserve half the uniform price reserve.
Positivity and norm equivalence persist. The new operator and its
positive square root preserve the zero-trace space. Its correction
has radial derivative of norm at most $C_\phi\|U\|_w$ when applied
to $U$. The price operator after this correction still differs from
multiplication by $A_1$ by a precompact family of compact operators.
Thus the low and high projection split in the direct proof is unchanged.
For the nonmonotone case use identity throughout.

Pair the singular principal term first with $U$ itself. At fixed
time and price, integration by parts gives
$$
 -2\int wk U U_r/r=\int k(w'/r-w/r^2)U^2
 \le -\tfrac12\int wk U^2/r^2+C\int wU^2 .
$$
This follows first on compact tests, then by Hardy and density.
The $k_x$ term costs at most
$2\|k_x\|_\infty\|U_r\|_w\|U/r\|_w/\lambda$ in space-time,
absorbed by the singular reserve and a small part of radial diffusion.
Against the rank correction both terms cost at most
$C_\phi\|U\|_w\|U_r\|_w$ since $\phi/r$ is square integrable.
For $b_0$ the principal pairing with $U$ gives
$\int (wb_0)' U^2$ with $|(wb_0)'|\le Cw$.
To justify this at infinity use cutoffs of radius $n$ and derivative
$O(1/n)$ on $[n,2n]$, whose error is controlled by the weighted
square tail. The rank term costs at most $C_\phi\|U\|_w\|U_r\|_w$
by compact support. The remaining drift commutator is bounded as
in the real-line argument.

## Mixed flux and conclusion

On the half-line avoid any estimate of a Volterra primitive in the
polynomial weight. In distributions write directly
$$
 \partial_r C=\partial_r(c_1 F)-(\partial_r c_1)F+\partial_r C_* .
$$
Here $c_1=\rho\sqrt{d A_1}$ is uniformly Lipschitz in radius.
The undifferentiated product $(\partial_r c_1)F$ costs at most
$C\|U\|_w\|F\|_w$ after $D_x$ and testing. The same holds for
the derivative of $c_1 PF$ with a projection-dependent constant.
The BV correction $C_*$ is extended by zero to the left before
mollifying, so the small-error bound of the direct note still holds.
Testing against zero-trace functions introduces no boundary term.
The extra derivative of $B_\phi U-U$ in the diffusion and mixed
pairings costs only $C_{\phi,\lambda}\|U\|_w(\|U_r\|_w+\|F\|_w)$.
The contraction of $D_x$ in $L^2(w/d)$ is unaffected.

Choosing the projection error small and $\lambda$ large, the direct
energy inequality therefore holds with an additional positive
space-time term $c\|U/r\|_w^2$. Gronwall gives equality of the joint
laws at every time. For the fixed-denominator comparison of weighted
laws after any date, domination supplies the same integrability and
boundary trace. In the affine case the linear weight
$w e^{-j(W-1)}$ for fixed large $j$ remains comparable to $w$ with
logarithmic derivative $O((1+r)^{-1})$. Thus the linear step and
cylinder induction in the direct note prove equality of path laws
for the radius and price. Squaring the radius recovers the original
factor.

RadialComparison records scalar algebra for the drift transformation,
boundary sign, commutator and perturbed reserve. The stochastic and
PDE arguments above are analytical. This does not identify all
solutions of the general existence theorem.
