# Trading conditional localization against multiplier variation

Use the coefficient assumptions and joint point start of
[one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md), with Hölder
exponent $\alpha\in(0,1]$. Denote by $K(t,x)$ the factor Hölder
seminorm of $V(t,x,\cdot)$, assumed uniformly bounded.
The following gives a sufficient condition for full path uniqueness
without a separate conditional tube assumption.

Suppose the reference density has the spatial comparison of
[spatial continuation](SPATIAL_CONTINUATION_WEIGHT.md) on all positive
strips. Near zero assume that same comparison uniformly for the
**rescaled** density
$$
 f_t(X,Y)=t p_2(t,x_0+\sqrt t X,y_0+\sqrt t Y).
$$
Thus log density oscillation over distance $h/\sqrt{1+X^2+Y^2}$
is bounded by a common modulus tending to zero with $h$.
Put $R=\sqrt{1+X^2}$. Assume for some
$1/(2+2\alpha)<\beta<1/2$ and $p>1+2\alpha$ that
$$
 K(t,x)\le C(1+t^{1/2-\beta}R)^{-(p+1)/2}. \tag{1}
$$
This restricts multiplier variation in the wings at early times.
For example it allows arbitrary uniformly Hölder dependence within
$|x-x_0|\le t^\beta$ and a factor-independent multiplier outside
twice this radius. There is no restriction of this type on the
target $a$. For $\alpha=1$ the active price radius can be
$t^\beta$ for any $1/4<\beta<1/2$, larger than the diffusive scale.

## 1. A general entrance test

For any fixed Lipschitz center $m$ through the initial point put
$w=(1+(y-m(x))^2/t^{2\beta})^{p/2}$. The actual quantity required
in the flux estimate is
$$
 \sup_x K(t,x)^2\,t^{\beta(1+2\alpha)}
 \int w\,\pi_2^2dy=o(1). \tag{2}
$$
Here and below suprema are essential. Also require
$\int w p_2^2$ integrable on closed positive strips near zero.
Indeed subtract $V(t,x,m(x))$ in the difference of conditional
means. The squared cost in the dual weight is bounded by
$K^2 t^{\beta(1+2\alpha)}\int |z|^{2\alpha}(1+z^2)^{-p/2}dz$,
finite by the chosen $p$. Thus (2) absorbs both nonlinear flux
errors, with no condition on $\pi_2$ at prices where $K=0$
apart from the strip input. The new weight has nonpositive time
derivative and logarithmic spatial derivatives bounded by
$C t^{-\beta}$. The factor marginal tail estimate of the one-sided
proof holds for every fixed polynomial power since all rescaled
moments are bounded and $\beta<1/2$. Thus the identical strip
recovery, initial dissipation trace and path restart apply.

For instance even without (1) or the rescaled comparison, a uniform
bound $\|\pi_2\|_\infty\le Ct^{-1/2}$ and conditional moment
$\pi_2(|y-m(x)|^p)\le Ct^{\beta p}$ suffice for (2) when
$\beta>1/(2+4\alpha)$. This permits a broader conditional spread
than the earlier fixed diffusive tube.

## 2. Verification using only the scaled joint comparison and (1)

Bounded SDE coefficients give a uniform Gaussian probability tail
in rescaled variables. The ball averaging and chaining argument
of the spatial continuation note gives upper and lower Gaussian
density envelopes for $f_t$ with uniform constants. In particular
the strip input above holds. For the conditional density $g_t(Y|X)$
in rescaled coordinates, the same argument gives
$$
 \sup_Y g_t(Y|X)\le C R,\qquad
 g_t(Y|X)\le C e^{-cY^2}\quad (|Y|>C_0R).
$$
Indeed outside the cone divide the joint upper bound by the
price lower bound; inside use a factor segment of length comparable
to $1/R$ on which the density is comparable. These estimates do
not assert uniform concentration around one conditional center.

Take $m=y_0$. Integrating the conditional moment on the cone and
its complement yields
$$
 \int w\pi_2^2dy\le Ct^{-1/2} R(1+t^{1/2-\beta}R)^p .
$$
Multiply by the prefactor of (2), use (1), and bound
$R/(1+t^{1/2-\beta}R)\le t^{\beta-1/2}$. The result is at most
$C t^{\beta(2+2\alpha)-1}$, tending to zero. This gives nonlinear
entrance. The unscaled spatial comparison on positive strips then
gives continuation to $T$ and equality of path laws.

Neither the scaled comparison nor the wing restriction is derived
from (H), (L), (C). In particular (1) does not cover a price-independent
nonconstant multiplier. The general test (2) remains available in
that case. This is an analytical result without Lean verification.
