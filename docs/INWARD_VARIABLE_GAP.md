# Inward transport and variable factor variance without an upper mean test

> **Scope correction.** [Necessary wing growth](NECESSARY_WING_GROWTH.md) rules out a uniformly bounded reference mean on either wing for the exponential examples under its assumptions. This also excludes an affine log-mean scale. The coefficient checks below do not establish applicability to those examples.

## Statement

In either version of [the no-upper-mean comparison](NO_UPPER_MEAN_TEST.md)
replace the unit factor diffusion by $\sqrt D$ and the drift by
$b_0(t,x,y)+\beta(t,x,y)$. Keep the bounded uniformly spatially
Lipschitz assumption on $b_0$. With $B=\sqrt W$ as in that proof
and $z=y-c(x)$ in the moving version, $z=y$ in the fixed version,
assume

* $0<d_-\le D\le d_+<\infty$ and
  $|D_y|+(1+B)|D_x|\le C$ in the weak spatial sense.
* $\beta$ is uniformly Lipschitz in space, zero at $z=0$, and
  $z\beta\le0$. Thus $|\beta|\le C|z|$.
* In the fixed version take the exponent $L$ in the reference
  weight sufficiently large as specified below. In particular
  the condition is finite for $W=1+e^y$.

The coefficients may be Borel in time. Keep the remaining
hypotheses of the chosen theorem. Then the same comparison holds.
In particular for the fixed version no test on a competitor is
added. For the moving version only the lower mean test of that
note remains. Inward drift about the moving center includes
$-k(t)(y-c(x))$ with bounded measurable $k\ge0$. This is not
a claim that arbitrary uncentered drift about zero satisfies that
condition for unbounded $c$.

## 1. The factor second derivative

Use $v,f,H_N,E_N,Q_N$ from the linked proof with
$H_N=(-\partial_x-1/2)B_N$ and
$v=f+KH_N^*H_Nf-f_{yy}$. Choose the logarithmic truncations
$B_N=\exp(N\tau((\log B)/N))$, where $\tau$ is smooth, equal
to the identity on $[-1,1]$, constant beyond $[-2,2]$, with
$0\le\tau'\le1$ and $\tau(0)=0$. Write $\lambda_N=\partial_y\log B_N$.
Then $B_N\le1+B$ and $\lambda_N$ is bounded independently of
$N$. In the moving case $\log B=z/2$, so
$|\beta\partial_x\lambda_N|\le C$ by the scaled transition width.
In the fixed case $\partial_x\lambda_N=0$.

The new principal factor pairing satisfies
$$
 \langle v,D f_{yy}\rangle
 \le -\|\sqrt D f_{yy}\|^2-K\|\sqrt D H_N f_y\|^2
       +C_K(\sqrt{E_N Q_N}+E_N).
$$
Indeed $H_N(D f_{yy})=D H_N f_{yy}-B_N D_x f_{yy}$,
with bounded $B_ND_x$. Integrate the first term once in $y$
using $H_N f_{yy}=\partial_y(H_N f_y)-[\partial_y,H_N]f_y$.
The commutator is $\lambda_N H_N-(\partial_x\lambda_N)B_N$.
Use $\|B_N k\|\le2\|H_N k\|$ and bounded $D_y$.
This calculation is first on smooth tests and extends by
$H^2$ approximation at fixed truncation.

The principal mixed flux $J$ gains a factor $\sqrt D$.
Use $\|J/\sqrt D\|$ against $\|\sqrt D H_N f_y\|$ in Young's
inequality. This restores the original gap in (1) of the linked
proof, with positive fractions of both parts of $Q_N$ left.
The factor multiplier $p$ used to define $v$ gives, with
$u=p_y/p$, the lower terms from the second derivative
$-2\partial_y(uDv)+(u_y+u^2)Dv$. Their coefficients and
price derivatives are bounded, so (2) there applies.
The common mixed projection remainder only differentiates
$\sqrt D$ in the factor once.

## 2. Inward transport

In a diagonal component the extra pairing is
$$
 2\langle v,\beta f_y+\beta u f\rangle . \tag{1}
$$
Off diagonal, multiplication by the initial $Z$ gives an extra
bounded coefficient $2\beta Z_y$ before the time scaling,
since $Z_y$ is compactly supported in $z$. Its price derivative
is bounded as well. On positive strips $p$ changes by the smooth
projection multiplier. Outside bounded $z$ this is a constant
multiple of the initial multiplier. In the following estimates
constants may depend on the fixed strip approximation.

First clip $\beta$ at any height, preserving the sign and all
bounds uniformly. The contribution from the $f$ component of
$v$ in (1) is $\int(2\beta u-\beta_y)f^2$. The contribution
from $-f_{yy}$ is
$$
 \int(\beta_y+2\beta u)f_y^2+2\int(\beta_y u+\beta u_y)ff_y .
$$
In the moving case outside bounded $z$, $u=1/2+L\operatorname{sign}z$
and $u_y=0$. In the fixed case
$u=(\log B)' + Ly/\sqrt{1+y^2}$ outside a bounded set.
For this version choose $L$ large enough that on the exterior
$$
 2\,\operatorname{sign}(z)\,u\ge |u_y|+1,\qquad
 \operatorname{sign}(z)(u-\lambda_N)\ge0
$$
uniformly in $N$. This is possible since $(\log B)'$ and
$(\log B)''$ are bounded, $L/(1+y^2)^{3/2}$ tends to zero
for fixed $L$, and $|\lambda_N|\le\|(\log B)'\|_\infty$.
For example $L>4+4\|(\log B)'\|_\infty+2\|(\log B)''\|_\infty$
suffices after enlarging the exterior radius. Both inequalities
hold in the moving case too. Thus the terms involving $\beta u_y$
are absorbed by the favorable sign of $2\beta u$ outside that
set. The total upper cost so far is $C E_N$.

For the price part of (1) use the exact expansion
$$
 H_N(\beta f_y+\beta u f)=
 \beta\partial_y(H_Nf)+\beta(u-\lambda_N)H_N f
 +B_N\{\beta(\partial_x\lambda_N)f-\beta_x f_y
                        -(\beta u)_x f\}.
$$
The first term paired with $2K H_Nf$ gives
$-K\int\beta_y|H_Nf|^2$ and the second is favorable outside
bounded $z$. In the braces all coefficients are bounded, since
$u_x$ vanishes outside bounded $z$ and the scaled truncation
controls $\beta\partial_x\lambda_N$. Hence (1) is at most
$C_K(E_N+\sqrt{E_NQ_N})$. This is absorbed as before without
dividing by the gap. These calculations are for the unscaled
diagonal operator, not for derivatives of the competing mean.

## 3. Limits and conclusion

Use the order of limits of section 3 of the no-upper-mean proof.
For fixed factor smoothing, weighted fluxes have every exponential
spatial weight on positive strips. In fact bounded factor variance,
linear drift growth and the scalar Gaussian marginal give all fixed
exponential moments of the factor by the pathwise integral
inequality and the bounded-quadratic-variation martingale tail.
The forcing term involving the price path uses
$\int_0^t|X_s|\,ds$, controlled by Jensen in time and the scalar
marginals. The same argument gives the required small-time
displacement moments. Thus the drift clips can first be removed
for fixed smoothing and resolvent truncation by dominated convergence
in (1), pairing the smoothed $v$ times the drift against $f,f_y$.
The resolvent constants grow at most exponentially in $N$ and the
new truncation errors are supported where $|\log B|>N$, hence
where $|x|+|y|\ge cN-C$. The previous tail argument applies.

Smoothing the factor flux adds a second derivative commutator
$(Dd)^\epsilon-Dd^\epsilon$ before weighting. Its weighted norm
is $O(\sqrt\epsilon)$ on each positive strip and it pairs with
$f_{yy}$ and lower derivatives, paid for by $Q_N$ and $E_N$.
The transport commutator obeys the same bound by spatial
Lipschitz continuity. Only the normalized price error requires
the inverse gap, and that estimate is unchanged. For the Fourier
trace freeze the factor Brownian loadings $\sqrt D\rho$ and
$\sqrt D\sqrt{1-\rho^2}$ at the initial point. Spatial Lipschitz
continuity and the displacement moments give the same order of
squared coupling error as in the unit case. The unbounded drift
contributes $O(t^2)$ by its uniform second moment.

Consequently (3) of the linked proof still holds with possibly
different constants. Its Grönwall and trace argument proves
one-time equality and the same fixed-law qualification gives
trajectory uniqueness.

For instance the fixed version includes the coefficient choices
$V=1+e^y$, $\beta=-k(t)y$, $D=D(t,y)$ bounded uniformly positive
and uniformly Lipschitz in $y$. This does not verify the required
reference estimates for those coefficients. The theorem is
analytical without Lean verification and does not resolve
(H), (L), (C) alone.
