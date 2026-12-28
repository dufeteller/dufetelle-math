# Weak versus strong comparison with the reference conditional density

The price flux has an exact coercive pairing in the metric of the
**reference conditional law**. The mixed flux has a different center,
but their difference is a scalar times a factor-regular profile.
This avoids differentiating the conditional mean of the competing law.

[ReferenceMetric.lean](../LSV/Calibration/Comparison/ReferenceMetric.lean)
checks both flux decompositions at the scalar level, the integrated
price identity and reserve, the correlation inequality, preservation
under averaging and a Hilbert space contraction given the integration
by parts bound. The following PDE proof is outside Lean.

## Statement

Use log price on the real line with drift $-A/2$, variance $A=aV/M$,
factor drift $b$, variance $d=\eta^2$ and covariance $c=\rho\sqrt{Ad}$.
Take (H), point initial price $x_0$, the same initial factor distribution
and the same calibrated price density $q$, with $\int_0^T\|q_t\|_2^2dt<\infty$.
Assume on the real factor line

* $V$ after a common positive time and price scaling, and $d$, are
  bounded above and bounded away from zero. The drift is bounded and
  $|\rho|\le\kappa<1$. The variance $d$ is uniformly Lipschitz in both
  spatial variables. The normalized $V$ and $\rho$ are uniformly
  Lipschitz in the factor. All time dependence may be measurable.
* A calibrated reference has density $p_2=q r$ with $r(t,x,\cdot)$ a
  positive probability density. Its logarithm is uniformly Lipschitz
  in time and both spatial variables, including a version at time zero
  with $r(0,x_0,\cdot)$ the common initial factor density.

Then **every calibrated weak solution** with these data has the same
one-time joint laws and the same path law. No smoothness or entropy
identity for the competing density is assumed. These assumptions are
stronger than the general existence hypotheses, in particular on the
reference law. No smallness of the finite contrast or of $\kappa$ is needed.

## Resolvent and weighted test

Use $w=1/r$, $R=(\partial_x+\lambda)^{-1}$ and $D=\partial_xR=I-\lambda R$.
For any positive weight $W$ with $|W_x|\le L W$, $\lambda>L$, the kernel
$1_{x>0}e^{-\lambda x}$ and Young's inequality give
$\|R\|_{L^2(W)}\le(\lambda-L/2)^{-1}$. In fact $D$ is a contraction:
with $v=Rf$, integration by parts gives

$$
\int W f^2=\int W(v_x^2+\lambda^2v^2)-\lambda\int W_x v^2
\ge \int W v_x^2.
$$

This holds by density, first on compact inputs, then by continuity.
Use these estimates for $W=w$ and $w/d$ and for the same weights with
$w$ replaced by $w_n=\min(w,n)$. All logarithmic derivative bounds
are uniform in $n$. The density $r$ is uniformly bounded by normalization
and the log slope bound in $y$, so the weights also have a positive
lower bound for $n\ge1$.

Write $u$ for a joint density or a difference, $J$ and $Z$ for its
price and covariance fluxes or their differences, and $v=Ru$. Then

$$
2v_t=R(\partial_{xx}+\partial_x)J+
\partial_y\{R\partial_y(du)-2R(bu)+2DZ\}.
$$

Testing by $w v$ gives the time derivative of $\int wv^2$ less
$\int w_t v^2$. The price pairing equals

$$
-\int w u J+\int(w-w_x)vJ+\lambda(\lambda-1)\int wvRJ .
$$

Indeed $R(\partial_{xx}+\partial_x)=\partial_x+1-\lambda+
\lambda(\lambda-1)R$. The last two terms cost
$C_\lambda\|v\|_w\|J\|_w$. The factor test differentiates to
$w v_y+w_yv$. The leading factor diffusion comes from

$$
R(d u_y)=d v_y-R(d_x v_y).
$$

It contributes $-\int wd v_y^2$ up to $O(1/\lambda)\|v_y\|_w^2$
and $O(\|v\|_w\|v_y\|_w)$ from the weight. The term $R(d_y u-2bu)$
costs at most $C\|u\|_w(\|v_y\|_w+\|v\|_w)/\lambda$.
Constants in these errors are independent of large $\lambda$.
Keep the full operator $D$ on the mixed flux.

## Acquiring density estimates for a weak law

For each positive law, disintegrate per unit price and convolve only in
$y$ with $\phi_\epsilon$, a smooth nonnegative probability kernel supported
on $[-\epsilon,\epsilon]$ and strictly positive inside. Denote the outputs
by $u_\epsilon,J_\epsilon,Z_\epsilon$ and set $v_\epsilon=Ru_\epsilon$.
For fixed $\epsilon$ these functions and their factor derivatives are in
unweighted space-time $L^2$ by the scalar bound. Work first with $w_n$.
The smoothed equation has the price triple
$H^1_x(L^2_y),L^2,H^{-1}_x(L^2_y)$ for $v_\epsilon$, so the weighted
energy identity holds by time regularization. Its trace is the convolved
initial measure after applying $R$, by the weak equation up to zero
extended to Schwartz tests. Explicitly it is the product of the shifted
resolvent kernel and the convolved initial factor density. Its squared
$w_n$ norm is bounded independently of $n,\epsilon\le1$ by the log slope
bounds on $r$ and the choice of $\lambda$.

For the factor term write
$\partial_y(du)_\epsilon=d\partial_y u_\epsilon+e_\epsilon$.
The error is bounded in absolute value by the convolution of the positive
law with $\operatorname{Lip}_y(d)|s\phi_\epsilon'(s)|$.
This kernel is bounded by a constant times the triple convolution
$\phi_\epsilon*\phi_\epsilon*\phi_\epsilon$, by scaling and strict
positivity of the latter on the closed unit support at scale one.
Thus $\|e_\epsilon\|_{w_n}\le C\|u_\epsilon\|_{w_n}$ by the uniform
translation bounds of the weights. The drift satisfies
$|(bu)_\epsilon|\le\|b\|_\infty u_\epsilon$.
After $R$ these errors are small as above. No derivative of the
conditional price coefficient is taken.

Put $E_\epsilon=\int w_n u_\epsilon J_\epsilon$ and
$F_\epsilon=\int w_n d |(v_\epsilon)_y|^2$. Both control their respective
squared norms by uniform ellipticity. Positive averaging and Cauchy-Schwarz
give $Z_\epsilon^2\le\kappa^2 J_\epsilon(du)_\epsilon$ and
$(du)_\epsilon\le (d+C\epsilon)u_\epsilon$.
By contraction of $D$ in $w_n/d$, the principal mixed term is at most
$2\kappa(1+C'\epsilon)\sqrt{E_\epsilon F_\epsilon}$.
The weight derivative costs $C\|v_\epsilon\|_{w_n}\sqrt{E_\epsilon}$.
Choose $\lambda$ large and $\epsilon$ small to retain a fixed part of
the gap $1-\kappa$. Young's inequality absorbs lower terms, then
Gronwall bounds the time integral of $E_\epsilon+F_\epsilon$ uniformly
in $n,\epsilon$. Monotone convergence in $n$ and weak compactness as
$\epsilon\to0$ give a joint density $u\in L^2(w\,dt\,dx\,dy)$ and
$\partial_y Ru$ in the same space. The distributional limit identifies
the original law at almost every date.

All fluxes now belong to weighted $L^2$. The unsmoothed test for the
difference follows by first using $w_n$ and smoothing again. In fact
$e_\epsilon\to d_y u$ strongly in weighted $L^2$ by the uniform kernel
bound and density of compact smooth functions (for smooth inputs use
the ordinary product rule). Also $\partial_y v_\epsilon\to\partial_y v$
strongly by translation continuity. Pass first in smoothing and then
in $n$ by dominated convergence including at almost every terminal date.
The initial difference is zero. This supplies the identity used below.

## Exact cancellation for the difference

Now $u=p_1-p_2$, $m=\int V u\,dy/M_2=q(z^2-1)$,
$z=\sqrt{M_1/M_2}$ and $G=u-mr$. Write $A=A_1$, $c=c_1$.
At every relevant section one has

$$
J=A G,\qquad Z=cG+m\frac{z}{1+z}cr,\qquad
\int w u J\,dy=\int w A G^2\,dy,\qquad
\int w G^2\,dy=\int w u^2\,dy+m^2 .
$$

Indeed $\int AG=0$ by calibration and $\int u=0$ by the common marginal.
Let $E=\int w A G^2$ and $F=\int wd v_y^2$ in space. The principal
mixed term using $cG$ costs at most $2\kappa\sqrt{EF}$ as before.
For $Z_0=m z c r/(1+z)$ one has
$\|\partial_y Z_0\|_w\le C\|m\|_{L^2_x}$, since $c,c_y$ and
$\partial_y\log r$ are bounded and $\int r=1$. Integrate the whole
correction against $wv$ as $2\int wv D\partial_y Z_0$.
This costs only $C\|v\|_w\sqrt E$. All flux norms and $\|u\|_w$ are
bounded by $C\sqrt E$. Choosing $\lambda$ as above yields

$$
\|v(t)\|_w^2+c_0\int_0^t(E+F)\,ds
\le C_\lambda\int_0^t\|v\|_w^2\,ds .
$$

Gronwall proves equality at almost every time and weak continuity gives
every date.

## From dates to trajectories

Both laws now solve the same fixed martingale problem, since changes on
null price sections have zero occupation time under either law. Induct
on observation dates. Weight both laws by the same past cylinder indicator
and restart at its last date. The initial weighted joint measures coincide
by the induction hypothesis. For subsequent dates these positive sublaws
are dominated by the original laws. They solve the fixed forward equation
by the martingale property. The preliminary smoothing argument still
applies. At the restart date the common initial sublaw is dominated by
$q_s(x)r(s,x,y)$, so after smoothing and applying the positive resolvent
its initial weighted norm is bounded by the log slope estimates and
$\|q_s\|_2$ whenever this is finite. One may first take all positive
observation dates in the full-measure dense set where this holds, then
pass to all dates by path continuity. At time zero domination by the
original point-price initial law gives the previous kernel bound.

For the weighted difference the two price marginals need not agree.
However the fixed denominator gives $J=Au$, $Z=cu$ exactly. The same
energy argument applies with $G=u$ and no scalar correction, so the
weighted joint laws agree at every subsequent date. This closes the
induction and identifies the path laws without assuming well-posedness
of an auxiliary martingale problem.

## A calibrated example starting immediately at the point price

Let $r(y)$ be proportional to $\exp(-\sqrt{1+y^2})$, and take factor
initial density $r$, target one, $d=1$, and Gaussian target log-price
density $q$ from $x_0=0$. Choose a smooth compactly supported $f(y)$
and smooth compactly supported $\psi(t,x)$ on the closed time strip,
possibly nonzero at time zero. Set $\phi=t^2\psi$ and

$$
V=1+\phi f'/r,\qquad \rho=t\,\xi(t,x,y),\qquad c=\rho\sqrt V ,
$$

where $\xi$ is smooth with compact spatial support. Scale the perturbations
so $\inf V>0$ and $\sup|\rho|<1$. Put

$$
b=\frac{r'}{2r}+
\frac{(\partial_{xx}+\partial_x)(q\phi)f}{2qr}
+\frac{\partial_x(c q r)}{q r}.
$$

The factors $t^2,t$ cancel all short-time singularities of the Gaussian
price derivatives after division by $q$. The resulting coefficients are
bounded, spatially Lipschitz and smooth up to zero after continuation.
The product $q r$ has $M_2=1$ and solves the forward equation directly:
the drift cancels the stationary factor term, extra price term and
mixed derivative. The fixed linear SDE is uniformly elliptic with smooth
bounded spatial derivatives, so backward testing identifies its marginals
with this product. It gives the required reference. Fixed-law path
uniqueness follows from spatial Lipschitz continuity. Thus the comparison
applies to all calibrated weak competitors, without an entropy assumption
on them. Nonconstant perturbations can start at arbitrarily small
positive times. Scaling a negative minimum close to $-1$ gives arbitrary
finite contrast. These data satisfy the coefficient conditions of the
existence theorem with potential and rate function $1+y^2$.
