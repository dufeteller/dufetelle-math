# Mixed diffusion in the residual-current comparison

Use [price comparison](PRICE_CURRENT.md), including its regularity,
initial lower bound and finite initial support. Keep either its current
condition or the alternative [cell hypotheses](CELL_CURRENT.md).
Replace zero correlation by a spatially uniformly Lipschitz measurable
correlation $\rho(t,x,y)$ subject to the following **extra** bounds.
Write $R(t)=\sup_{x,y}|\rho(t,x,y)|$ and assume
$$
 R(t)\to0,\quad \int_0^T R(t)^2\,dt/t<\infty,\qquad
 \sup_t R(t)\,v_+/v_-<1 .
$$
Also require $|\beta|\le C(1+|z|)/\sqrt t$ with
$z=(x-x_0)/\sqrt t$. Then the two path laws coincide.
The contrast restriction here is a sufficient estimate. No assertion
is made that it is necessary. For example these correlation conditions
allow a nonzero constant times $(t/T)^\alpha$ for any $\alpha>0$
with sufficiently small amplitude. They exclude constant nonzero
correlation.

## Half of the normalization derivative cancels

Use $c_p=\rho\sqrt{adv/m}$ and $c_r=\rho\sqrt{adv/n}$.
In the equation for $2p_t$ the extra term is $2\partial_{xy}(c_p p)$.
Put $f=p/r$, $\lambda=m/n$, $\ell=\log(f/\lambda)$,
$U=\lambda_x/\lambda$, $B=p-\lambda r$ and $G=(c_r r)_x/r$.
The mixed contribution to $2E'$ divided by two is exactly
$$
 \iint -c_p vp\ell_y(\ell_x+U/2)
 -\tfrac12 c_p v' B U
 +(1-\lambda^{-1/2})G(vp\ell_y+v'B).
$$
Indeed start with $c_p p(v\ell)_{xy}-c_r r(v(f-\lambda))_{xy}$.
Taking $c_p$ in both terms first gives
$-c_p[vp\ell_y(\ell_x+U)+v'BU]$ by
$f_x=f(\ell_x+U)$ and $f_y=f\ell_y$.
In the remaining term integrate in price once. The identity
$$
 ((c_r-c_p)r)_x=(1-\lambda^{-1/2})(c_r r)_x+c_p rU/2
$$
gives the claimed cancellation, without dividing by the correlation.
These computations use only first spatial derivatives of the covariance
coefficients. In the weak formulation one can first smooth the two
entropy tests on compact sets, passing their first derivatives against
the differentiated fluxes, then integrate by parts for the displayed
identities. Strip regularity and tails justify removing cutoffs.

## Principal quadratic form

All following estimates are per price section. Use $\langle g\rangle
=\int gp\,dy/q$, the cell note's $H,X,Y$, and put
$$
 P_x=\int avhD^2dy,\qquad P_y=\int dvp\ell_y^2dy .
$$
These are comparable to $qX^2,qY^2$. Price normalization gives
$$
 U=-\langle D\rangle+O((|\beta|+S)H),\qquad
 \ell_x=D+O(|\beta|H).
$$
Indeed differentiate $\int p=\int r$ and insert the expression for
$(\log r)_x$ in price comparison. The terms constant in the factor
drop out and the others are estimated by Hellinger and Cauchy-Schwarz.
In particular $|U|\le C(X+(|\beta|+S)H)$.

Write $D_0=D-\langle D\rangle/2$. Then
$\langle D_0^2\rangle=\langle D^2\rangle-3\langle D\rangle^2/4$.
Since $avh=av^2p/m$ this yields
$$
 2\left|\int c_p vp\ell_y D_0\,dy\right|
 \le 2 R(t)(v_+/v_-)\sqrt{P_xP_y}.
$$
Hence a fixed positive fraction of both dissipations remains.
A sharper sufficient condition replaces $v_+/v_-$ by a uniform bound
on the operator norm of $D\mapsto D_0$ in $L^2(v^2p\,dy/q)$.

## Remainders

Set $K=1+S+R(t)|\beta|$. The reference score formula gives
$|G|\le C(K+|s|)$. In detail, differentiating
$1/n=\int k/(qv)\,dy$ gives $|n_x|\le C(S+|\beta|)$ since
$a(\log(k/q))_x=s+\beta(n/v-1)$. Now differentiate $c_r$
and use $(\log r)_x$ as above. The $a,d,\rho$ derivatives are
bounded and every term with $n_x$ or $\beta$ carries $\rho$.
Thus $\int(p+r)G^2dy\le CqK^2$.
Inverse tilt and $|\lambda-1|\le CH$ imply
$\int |B|dy\le CqH$ and $\int |GB|dy\le CqKH$ by factoring
the square-root difference.

Replacing $\ell_x+U/2$ by $D_0$ costs at most $CqYKH$.
The $v'BU$ term costs at most $Cq(HX+KH^2)$ including its
correlation prefactor. The last mixed term costs at most
$CqH(KY+KH)$ since $|1-\lambda^{-1/2}|\le CH$.
Young's inequality therefore leaves
$$
 2E'\le CE-c\int q(X^2+Y^2)dx+
 C\int qH^2(W+R(t)^2\beta^2)dx,\qquad W=S^2+|\beta|S .
$$
Here $H$ can be used in the original production bound because that
bound only uses Hellinger estimates. The cell argument, if used,
is needed only for $W$. The added potential is at most
$C R(t)^2(1+z^2)/t$ so the original Gaussian splitting still gives
an integrable Osgood coefficient.

## Endpoints

The central Fisher argument allows strict correlation. In the
microscopic trace proof the rescaled mixed coefficient tends uniformly
to zero on bounded clocks because $R(t)\to0$. Thus the same limiting
Fourier argument applies, and the lower bound again gives the zero
entropy trace along a sequence. Osgood yields equality at all dates.
On positive strips the fixed coefficients admit a locally Lipschitz
square root by strict correlation, using the triangular representation
with independent Brownian drivers. This gives path law equality as in
price comparison. The [mixed trace argument](MIXED_TRACE.md) removes correlation decay
at the trace step, but not from the production estimate.
