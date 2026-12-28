# A uniform central scale estimate from positive-time energy

[Price-current comparison](PRICE_CURRENT.md) uses this estimate for the joint initial trace under additional hypotheses.

## Result

Use (H), a real factor, $X_0=x_0$ and any initial probability
of the factor. Work with bounded drift, bounded factor variance
$d$ bounded away from zero, $|\rho|\le\kappa<1$, and normalized
$0<v_-\le V\le v_+<\infty$ continuous at $(0,x_0,y)$ for all $y$.
Assume $V$ uniformly Lipschitz in price and $d$ and
$\rho\sqrt{dV}$ uniformly Lipschitz in the factor. All these
Lipschitz conditions may be read as bounded weak derivatives in
the indicated variables. Write $p$ for the joint density of a
calibrated weak solution and $q$ for its price density.

Suppose on compact positive-time price rectangles near the starting
price, with integration over the **entire** factor line,
$\int|\nabla p|^2/p<\infty$ (the spatial Fisher condition).
No control on its growth towards time zero is required.
Alternatively it suffices to assume $M_x\in L^2_{\rm loc}$ there
if $V,d,\rho$ are uniformly Lipschitz in both spatial variables.
Here $M=E[V\mid X]$. Then for fixed $0<c<C$ and $R<\infty$,
$$
 \int_{c r^2}^{C r^2}\int_{|x-x_0|<Rr}|M_x|^2dx\,dt
 \le C_{c,C,R} r
$$
at all sufficiently small $r$. Consequently **every central dilation**
has the canonical limit of [the scalar energy theorem](FORWARD_SCALAR_ENERGY.md).
The two alternatives concern the particular solution under study.
This does not prove that every weak solution has the required
positive-time regularity.

## Uniform logarithmic integrability in scaled variables

Use $s=t/r^2$, $z=(x-x_0)/r$, $w=y/r$ for this estimate, with
no clock adjustment. All densities below are in scaled variables.
Let $\nu_r$ be the law of $Y_0/r$. For a smooth probability
$d_0(u)=c_0\exp(-\sqrt{1+u^2})$ put
$$
 \pi(z,w)=\int d_0(z)d_0(w-u)\,\nu_r(du).
$$
This time-independent density has bounded logarithmic gradient.
On any fixed bounded scaled time interval,
$$
 \int p\,|\log(p/\pi)|^2\,ds\,dz\,dw\le C .
$$
Indeed condition on the initial factor. The scaled centered
two-dimensional displacement has bounded adapted drift and bounded
uniformly elliptic covariance with constants independent of $r$
and the initial value. Brownian increments retain their law after
conditioning on the initial sigma field. The parabolic Krylov
estimate in dimension two gives a space-time density bounded in
$L^{3/2}$ uniformly, by duality with $L^3$. For the precise
occupation estimate see [Lemma 5.4](https://d-nb.info/1250343143/34#page=27);
use a deterministic horizon and let the stopping radius grow.
The displacement also has bounded second moment by Itô isometry.
For each conditional density $f$ these facts bound
$\int f\log_+^2(f/(d_0\otimes d_0))$ by
$C\int(f^{3/2}+(1+|z|^2+|w|^2)f)$ in centered coordinates.
Translate back and mix, using convexity of $x\log_+^2 x$ and
Jensen with the reference densities as weights. For the negative
log part use boundedness of $x\log_-^2 x$. This argument does
not charge the entropy of the initial mixing law.

## Price score and centered dissipation

Work on a slightly enlarged fixed scaled rectangle with $s>0$.
Here $q$ has uniform upper and positive lower bounds by the
[central transition estimate](FULL_TARGET_WINGS.md).
Also $\int |q_z|^2/q\le C$ there. Indeed the scalar equation in
divergence form is $2q_s=\partial_z(a q_z+(a_z+r a)q)$, with
$a$ evaluated in the original coordinates. Testing locally by a
squared cutoff times $q$ gives the bound. To justify this before
differentiability, smooth in price and write
$(aq)_\epsilon'=a q_\epsilon'+
\int\varphi_\epsilon'(z-u)(a(u)-a(z))q(u)du$.
The remainder is uniformly locally bounded by the Lipschitz and
density bounds. Absorb against the elliptic derivative term and
pass by weak compactness.

Set $A=aV/M$, $c_m=\rho\sqrt{Ad}$, $S=p_z/p$, $T=p_w/p$ with
zero convention on vacuum, and let $\langle\cdot\rangle$ denote
averaging with density $Ap/(aq)$ in the factor. Write
$L=V_z/V$, $m=\langle S\rangle$, $U=S-m$ and $Q=q_z/q$.
For each fixed scale the assumed Fisher condition gives the weak
quotient formulas
$$
 M_z/M=m+\langle L\rangle-Q,\qquad
 (Ap)_z=Ap(U+Q+a_z/a+L-\langle L\rangle).
$$
Moreover $m=Q-\int U p\,dw/q$.
The scaled forward equation is $2p_s=\partial_z J_1+\partial_w J_2$,
$$
 J_1=(Ap)_z+rAp+2(c_m p)_w,\qquad
 J_2=(dp)_w-2r b p.
$$
Only the factor derivative of the mixed coefficient is used.
With constants uniform in $r$, put $I=\int p(S^2+T^2)dw$.
Then
$$
 \int (S J_1+T J_2)dw\ge c_1 I-C q(1+Q^2),\qquad
 \int |J|^2/p\,dw\le C[I+q(1+Q^2)] .
$$
Indeed the centered quadratic part is
$\int p(A U^2+2c_m UT+dT^2)dw$, coercive by the gap.
The subtraction of $m$ in the mixed term costs nothing in
$\int 2S(c_m p)_w$ since $\int(c_m p)_w=0$ by integrability.
The price square uses $\int Ap U=0$. All other terms are bounded
by Young using $qm^2\le2qQ^2+2\int pU^2dw$.
The same formulas imply $q|M_z|^2\le C[I+q(1+Q^2)]$.

## Local entropy test

Take a smooth compact cutoff $\chi(s,z)$ on the enlarged rectangle,
equal to one on the desired one. Testing by $\chi^2\log(p/\pi)$
and integrating in time gives
$$
 \int\chi^2(SJ_1+TJ_2)=
 2\int(\chi^2)_s [p\log(p/\pi)-p+\pi]
 +\int\chi^2 J\cdot\nabla\log\pi
 -2\int\chi\chi_z J_1\log(p/\pi).
$$
All integrals include the factor. The log bound, the bounded
reference score, Cauchy-Schwarz and the second flux bound charge
the right side by an arbitrarily small multiple of $\int\chi^2 I$
plus a uniform constant. Absorb with the first flux bound.

For details of the chain rule, convolve $p,J$ spatially on the
larger rectangle using a compact smooth kernel and regularize the
density by adding $\delta\pi$ without changing the equation.
On compact sets use ordinary differentiation after convolution
(the time derivative is locally integrable and the density is
bounded below there). First remove $\delta$, then the convolution.
For the score products, the squared smoothed flux and squared
smoothed gradient divided by smoothed density are bounded by the
convolutions of $|J|^2/p$ and $|\nabla p|^2/p$ by Jensen. These
are locally uniformly integrable. on vacuum the bounds converge
to zero. For logarithmic terms use the same Jensen argument for
the positive squared logarithm with the smoothed reference, whose
ratio to the original one tends uniformly to one by its log
derivative bound. The negative part is bounded by a multiple of
$\pi$. One may first insert compact factor cutoffs, then exhaust
using integrability of the products and bounded cutoff derivatives.
The centered cancellation is made only after exhaustion.

It follows that $\int I\,ds\,dz$ on the target rectangle is
bounded uniformly in the scale, and hence so is $\int |M_z|^2$.
The change back to physical variables multiplies this last integral
by $r$, as claimed.

## Scalar alternative for positive-time regularity

This preliminary argument works at a fixed scale. no uniform
bounds are used here. On larger positive-time rectangles all
covariance entries $D_{ij}$ have spatial oscillation over a ball
of radius $\epsilon$ about $(z,w)$ bounded by
$$
 C\epsilon(1+\sqrt{A_\epsilon(s,z)}),\qquad
 A_\epsilon=\fint_{z-\epsilon}^{z+\epsilon}|M_z(s,u)|^2du ,
$$
by the one-dimensional spatial Sobolev bound and the stronger
coefficient assumptions. Smooth the forward equation in both spatial
variables with a squared smooth bump. In the flux write
$\partial_j(D_{ij}p)_\epsilon=D_{ij}\partial_j p_\epsilon+R_{ij}$.
Cauchy-Schwarz with the differentiated kernel gives
$$
 |R_{ij}|^2/p_\epsilon
 \le C (1+A_\epsilon)\fint_{\text{ball}}p .
$$
This has uniformly bounded integral on the rectangle times the
whole factor line since the factor integral of the ball average
is controlled by the local bound on $q$ and $M_z$ is locally
square integrable. The bounded drift flux has the same integrated
bound. Use the preceding entropy test for the smoothed equation,
now with the full symmetric covariance matrix in the principal
term, before centering. The logarithm bound persists by Jensen.
The Fisher integral is finite for fixed smoothing by the kernel
square bound, so the cutoff passage is legitimate. Uniform ellipticity
and Young yield a Fisher bound independent of smoothing, possibly
depending on the chosen rectangle and scale. Weak compactness of
the gradients of $\sqrt{p_\epsilon}$ proves the required finite
Fisher condition. Then apply the centered estimate, whose constant
does not depend on this preliminary bound.

The assumptions in this note are stronger than HLC. In particular
the conclusion identifies central profiles, not the laws at all
positive dates or on trajectory space.
