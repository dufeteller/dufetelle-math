# Local Fisher recovery and the conditional entropy chain rule for weak densities

This step addresses finiteness and the time integration in the
[normalized marginal argument](NORMALIZED_MARGINAL_ENTROPY.md).
It does not give the required uniform shrinking-window rate.

Work on open positive time strips, with the bounded elliptic
coefficient and correlation bounds of [centered flux](CENTERED_GAUSSIAN_FLUX.md),
bounded factor drift and bounded first spatial derivatives of
$a,V,s$. Assume a positive classical scalar marginal $q$, with
$B=q_l/q,B_l,C=q_u/q$ bounded on compact time-price boxes.
Let $f$ be a nonnegative conditional density of factor mass one
almost everywhere, satisfying the joint forward equation in
distributions after multiplication by $q$. Suppose
$$
 \partial_l n\in L^2_{\rm loc}(du\,dl),\qquad
 n=\int Vf\,dz,\qquad
 \int_K\int (1+|z|^2)f\,dz\,dl\,du<\infty
$$
on compact time-price boxes $K$. The moment condition follows
locally from joint second moments and a positive marginal lower
bound on compact sets. No pointwise lower bound on $f$ is imposed.
Then
$$
 \int_K\int |\nabla_{l,z}\sqrt f|^2<\infty. \tag{1}
$$
In particular the proof can first work on compact boxes without
assuming finiteness of any infinite weighted scale series.

## 1. A compact-kernel estimate

Use a product spatial mollifier $P_r$ with each factor a smooth
probability bump positive inside $(-r,r)$, obtained by scaling
a fixed bump with finite Fisher integral. Write $g=P_r f$ and
$I=\int|\nabla g|^2/g$ on a slice, zero quotient on the zero set.
Let $F=vf$, $J=s\sqrt v f$, $U=\partial_lP_r F$,
$W=2\rho\partial_l P_r J+\partial_zP_r(s^2f)$.
On an interior box with buffer $r$ put
$D_r=1+(2r)^{-1}\int_{l-r}^{l+r}|n_l|^2$.
Then
$$
 \int (U,W)\cdot\nabla\log g\ge cI-K D_r,\qquad
 \int (U^2+W^2)/g\le K(I+D_r). \tag{2}
$$
Indeed freeze the coefficients at the output point with denominator
$n(l)$. Every coefficient deviation on the kernel support has square
at most $Kr^2 D_r$ by the one-dimensional fundamental theorem.
Kernel Cauchy–Schwarz as in [Gaussian flux](GAUSSIAN_CALIBRATED_FLUX.md)
costs $K/r^2$ after integration in the factor, by the two finite
kernel Fisher integrals and conditional normalization. The frozen
matrix is coercive. For fixed $r$ this calculation also bounds
$I$ by $K/r^2$. No uniform smallness of $D_r$ is used.

In distributions the remaining terms have the form
$$
 2g_u=\operatorname{div}((U,W)+P_r L)+P_r N ,
$$
where
$$
 L=((2B+k)F,\ 2\rho BJ-2bf),\quad
 N=(-B_l+B^2+kB)F-2Cf .
$$
Here $k$ is the base price drift scaling. This follows by expanding
the scalar quotient and putting the first-order price term in
divergence form. On the enlarged box $|L|+|N|\le K_K f$.
These constants are local and will not enter the final chain rule.

## 2. Uniform local estimate with a time cutoff

Take the fixed factor probability $\gamma=c(1+z^2)^{-2}$,
$\ell=\log(g/\gamma)$, $H=\int g\ell$, $M=\int(1+z^2)g$.
For every $\epsilon>0$,
$$
 \int g\ell^2\le K_\epsilon M+\epsilon I^{1/2}.
 \tag{3}
$$
Indeed the negative part costs a constant by boundedness of
$x\log_-^2 x$. For the positive part use
$\sup_z g\le 2\|\sqrt g\|_2\|\partial_z\sqrt g\|_2\le\sqrt I$,
$\log^2(1+z^2)\le K(1+z^2)$ and subpower logarithmic growth.

Let $\theta=\eta(u)^2\beta(l)^4$ with smooth compact cutoffs in
$[0,1]$ equal to one on $K$. Test by $\theta(1+\ell)$ and integrate
over the full time support. The time term costs $2\int|\theta_u|H$.
Use (2), the bounded reference score and the bounds on $P_r L,P_r N$.
The price cutoff term costs at most
$$
 K\int |\theta_l|(I+D_r+1)^{1/2}(1+\int g\ell^2)^{1/2}.
$$
Consequently after Young the right side, apart from an arbitrarily
small multiple of $\int\theta I$, is bounded by
$$
 K\int\left[\theta D_r+
 (\theta+|\theta_u|+|\theta_l|^2/\theta)(1+\int g\ell^2)\right].
$$
Since the parenthesis of cutoff coefficients is bounded by
$K_{\eta,\beta}\sqrt\theta$, (3) and Young bound $\int\theta I$
uniformly by the integral of $1+M+D_r$ on the cutoff support
times local constants. The latter is uniformly finite by Fubini.

For justification at fixed $r$, the spatially convolved equation
has locally integrable time derivative, also integrable over the
factor by kernel derivative bounds. Use $g+\varepsilon\gamma$
in the logarithm and entropy primitive, and truncate the factor
by smooth cutoffs tending to one. For $0<\varepsilon\le1$,
$|\log(g/\gamma+\varepsilon)|\le|\ell|+\log 2$ on $g>0$.
All fluxes vanish almost everywhere on $g=0$ by the kernel
estimates. The differentiated test is
$(\nabla g-g\nabla\log\gamma)/(g+\varepsilon\gamma)$.
Thus weighted Cauchy–Schwarz, (3) and fixed-scale finiteness
justify both limits including the disappearing factor boundary
terms. The entropy primitive can be taken as
$(g+\varepsilon\gamma)\log((g+\varepsilon\gamma)/\gamma)$.
Finally $\sqrt{P_r f}\to\sqrt f$ strongly in local time-price
$L^2$ including the full factor by approximate identity convergence
in $L^1$. Weak lower semicontinuity gives (1).

## 3. Passing the entropy identity to the density

By (1) the unsmoothed total flux
$A=(F_l,2\rho J_l+(s^2 f)_z)+L$ satisfies
$\int_K\int|A|^2/f<\infty$ by the product rule and the assumption
on $n_l$. Write $2 f_u=\operatorname{div}A+N$.
For smooth positive factor probability references $h$ with
bounded spatial and temporal log derivatives and
$|\log h|\le K_K(1+|z|)$ on each box, the following identity
holds in distributions in time for smooth compact price tests $\psi$:
$$
 \begin{aligned}
 2\partial_u\iint \psi f\log(f/h)
 ={}&2\iint\psi_u f\log(f/h)-2\iint\psi f\partial_u\log h\\
 &-\iint\psi A\cdot(\nabla f/f-\nabla\log h)\\
 &-\iint\psi_l A_1(1+\log(f/h))
 +\iint\psi N(1+\log(f/h)).
 \end{aligned}
$$
All products with zero density are interpreted via weighted
$L^2$ representatives. To see this, first use the preceding
regularization with reference $\gamma$. For $D=A,\nabla f,N$
one has strong $L^2$ convergence on smaller time-price boxes
including the factor:
$$
 P_r D/\sqrt{P_r f}\longrightarrow D/\sqrt f .
$$
Indeed the squared norms of the integrands are dominated pointwise
by $P_r(|D|^2/f)$, converging in $L^1$. Differentiation gives
pointwise convergence almost everywhere including the zero set
by that same domination. Likewise $\sqrt{P_r f}(1+\ell)$ converges
strongly in $L^2$: the negative squared log part is dominated by
$K\gamma$, and the positive part by
$K g(1+z^2)+K g^2$. The squared densities converge in $L^1$
by local $L^2$ integrability of $f$ from (1) and the slice
supremum estimate; the weighted first moments here converge by
the assumed second moment and compact convolution. These bounds
give uniform integrability and tightness. The identity for $h$
follows by subtracting the weak equation tested against
$\psi\log(h/\gamma)$, with factor cutoff removed by the same
moment and flux bounds. Integrated endpoints use the absolutely
continuous representative of the tested entropy and agree with
the density integral at almost every date.

Thus on each positive compact time-price box the entropy test is
available for weak joint densities, including the bounded-score
tilted references with exponential floor when their log derivatives
are locally bounded. In particular local finiteness need not be
postulated for the density Fisher integral. This argument does
not give uniform constants near time zero or at remote prices,
nor does compact finiteness imply integrability for every
noncompact price weight. The scalar smoothness and local moment
Sobolev input must still be checked in any application. No Lean
verification is claimed.
