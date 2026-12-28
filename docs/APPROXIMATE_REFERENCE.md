# An approximate reference and singular initial factor laws

This variant of the [reference metric](REFERENCE_METRIC.md) needs no
time or space derivatives of the actual reference conditional density.
It tests the **difference** from time zero. The individual joint laws
need not be square integrable near zero. All PDE arguments here are
analytical. [ApproximateReference.lean](../LSV/Calibration/Comparison/ApproximateReference.lean)
checks the flux split, recentering, oscillation bound and the scalar
and Hilbert space absorption steps.

## Statement

Take the real-line coefficient assumptions of the reference metric note:
(H), bounded positive normalized $v_-\le V\le v_+$ and
$d_-\le d=\eta^2\le d_+$ with positive lower bounds, bounded drift,
$|\rho|\le\kappa<1$, uniform spatial Lipschitz bounds for $d$ and
uniform factor Lipschitz bounds for $V,\rho$. Let $X_0=x_0$ and take a
common initial factor distribution with finite second moment, possibly
a point. Use a common calibrated price density
$\|q_t\|_\infty\le C/\sqrt t$. One calibrated reference has joint
density $q r$. For a positive probability density $s(t,x,\cdot)$ write

$$
w=1/s,\quad e=\left(\int (r-s)^2/s\,dy\right)^{1/2},\qquad
\omega=\frac{\sup_y V-\inf_y V}{2M_2},\quad M_2=\int V r .
$$

Assume a proxy $s$ exists with globally Lipschitz logarithm in all
variables and $w\le C(1+y^2)$. With
$\underline A,\overline A$ uniform positive bounds for $A_i=aV/M_i$,
assume

$$
\delta=\sqrt{\overline A/\underline A}\,
\operatorname*{ess\,sup}_{t,x}\omega e
<\frac{1-\kappa}{1+\kappa}.
$$

Where $\omega=0$ the product is defined as zero without a restriction
on $e$. The condition concerns approximation, not the size of the
Lipschitz constant of the proxy. The conclusion is equality of path
laws with every calibrated weak competitor under these assumptions.

## The centered test

Use $u=p_1-p_2$ per unit price, initially a signed factor measure.
Set $m=\int V u/M_2=q(z^2-1)$, $z=\sqrt{M_1/M_2}$, $A=A_1$,
$c=\rho\sqrt{Ad}$ and $G=u-ms$. The price and covariance differences are

$$
J=A G-A m(r-s),\qquad
Z=cG+\frac{z}{1+z}mcs-\frac{mc}{1+z}(r-s).
$$

For density inputs $\int J=0$ gives $\int w u J=\int w G J$.
Also $\|G\|_{w,y}^2=\|u\|_{w,y}^2+m^2$ since $\int u=0$.
Subtract the midpoint of the range of $V$ before computing $m$.
Then $|m|\le\omega\|u\|_{w,y}$. Thus the price error measured in
$L^2(w/A)$ costs at most $\delta\|\sqrt A G\|_w$ and the last covariance
term in $L^2(w/d)$ costs at most $\kappa\delta\|\sqrt A G\|_w$.
Only the middle covariance term is differentiated in the factor.
Its derivative has weighted norm bounded by $C\|m\|_{L^2_x}$ since
$c,c_y$ and $\partial_y\log s$ are bounded.

## Bounds before joint density regularity

Here are details justifying the test even when both initial coordinates
are deterministic. Write $W=1+y^2$. The positive laws disintegrated per
unit price have total mass $q_t(x)$, and
$\int_0^T\!\int q_t(x)\int W\,dp_i\,dx\,dt<\infty$ by the scalar
density bound and the uniform second factor moment from bounded coefficients.
The same is true with the first $q_t$ replaced by $\|q_t\|_\infty$.

The marginal factor measures $\nu_t$ have densities in $L^2(W\,dt\,dy)$.
For a direct proof use their scalar forward equation with drift and
variance fluxes $B_t,D_t$ satisfying $|B_t|\le C\nu_t$ and
$d_-\nu_t\le D_t\le d_+\nu_t$. Convolve positively in $y$, put
$L=(\partial_y+2)^{-1}$ and $f=L\nu_\epsilon$. Then
$2 f_t=(\partial_y-2+4L)D_\epsilon-2(I-2L)B_\epsilon$.
Testing with $Wf$, the leading derivative gives
$-\int W\nu_\epsilon D_\epsilon+2\int W f D_\epsilon-\int W'fD_\epsilon$.
The remaining terms cost at most $C\|f\|_W\|\nu_\epsilon\|_W$
by boundedness of $L$. The initial norm of $f$ is uniformly bounded
by the second moment and the square-integrable exponential kernel
(use Jensen under the initial probability). The test follows for fixed
smoothing by weighted square integrability of the convolutions and
their derivatives, or by truncating the weight first. Absorption,
Gronwall and weak compactness prove the assertion.

Use $R=(\partial_x+\lambda)^{-1}$ and $D=\partial_xR$ with large fixed
$\lambda$ as in the reference metric note. Smooth in $y$ with a compact
probability mollifier of radius $\epsilon$. For either law,
$\|(p_i)_\epsilon\|_{L^2(W\,dt\,dx\,dy)}=O(\epsilon^{-1/2})$ by
squaring the convolution using its mass bound and the preceding
$q_t$ estimate. The same holds for bounded fluxes. For fixed smoothing
the price Hilbert triple identity for $v_\epsilon=Ru_\epsilon$ tested
against $w v_\epsilon$ is therefore available, with **zero initial
difference**. One can first truncate $w$ in that identity and then
pass by the fixed-smoothing bounds. As before, extend the weak equation
up to time zero to Schwartz price tests by cutoff.

For the factor diffusion write
$\partial_y(du)_\epsilon=d\partial_y u_\epsilon+b_\epsilon$.
The absolute error is bounded by the convolution of $p_1+p_2$ with
$C|y\phi'_\epsilon(y)|$, a kernel of uniformly bounded mass and radius
$\epsilon$. The price resolvent maps $L^1_x$ to $L^2_x$ by its exponential
kernel. Thus $\|R b_\epsilon\|_{L^2(W\,dt\,dx\,dy)}$ is uniformly bounded
by the two marginal density norms just proved. The same applies to
$R(bu)_\epsilon$. At this preliminary step these are bounded forcing
terms, not errors asserted to vanish.

## Closing the smoothed estimate

Use $G_\epsilon=u_\epsilon-ms$, keeping the original $m$. In the two
displayed flux formulas replace $G$ by $G_\epsilon$ on the right and
$J,Z$ by their convolutions on the left. The resulting errors tend to
zero in space-time $L^2(w)$. Indeed commuting $A,c$ through the convolution
costs $O(\epsilon)$ times the smoothed positive laws, hence
$O(\sqrt\epsilon)$ in norm. The terms involving $mr$ converge by
ordinary convolution continuity: $|m|\le2q\omega$ and
$\|r\|_{w,y}\le 1+e$ wherever $\omega>0$. Translations by at most one
are bounded in the weighted space by the log slope bound.

Moreover $|m|\le\omega\|u_\epsilon\|_{w,y}+b'_\epsilon$ by comparing
with $\int V u_\epsilon/M_2$, where
$b'_\epsilon\le C q\min(\epsilon,\omega)$ by Lipschitz continuity
and oscillation. Thus $b'_\epsilon e\to0$ in space-time $L^2(dt\,dx)$
by domination by $Cq$ (use zero on constant sections). The price flux
still has zero mass. With
$X=\|\sqrt A G_\epsilon\|_w$ and $Y=\|\sqrt d\,\partial_y v_\epsilon\|_w$
at each time the principal reserve, apart from errors tending to zero
in the indicated norms, is at least

$$
(1-\delta)X^2+Y^2-2\kappa(1+\delta)XY
\ge (1-\kappa-(1+\kappa)\delta)(X^2+Y^2).
$$

Indeed $D$ contracts in $L^2(w/d)$, so only the covariance remainder
after removing $mcs z/(1+z)$ enters this bound. Its removed term is
tested as $2\int wv_\epsilon D\partial_y(mcs z/(1+z))$ and costs
$C\|v_\epsilon\|_w X$. The price lower terms and derivatives of $w$
are estimated as in the reference note. The commutator
$R(d\partial_y u_\epsilon)=d\partial_y v_\epsilon-R(d_x\partial_y v_\epsilon)$
loses at most $C Y^2/\lambda$. Take $\lambda$ large, absorb the bounded
forcing terms by Young's inequality, and apply Gronwall. This bounds
$\int_0^T(X^2+Y^2)$ uniformly and proves $u,\partial_y Ru\in L^2(w)$.

Now pass again in the identity. The diffusion error $b_\epsilon$
converges strongly to $d_yu$ in weighted space-time by density and the
uniform convolution kernel bound applied to the signed density $u$.
Likewise $(bu)_\epsilon\to bu$. Thus after $R$ these terms cost at most
$C\|u\|_w/\lambda$ in norm. All other terms converge strongly by
convolution, including $\partial_y v_\epsilon$, and terminal energies
converge at almost every date. Absorb as above without a forcing term.
The zero trace and Gronwall yield equality of one-time laws by weak
continuity.

For path laws repeat for the difference weighted by a common past
cylinder event, starting at its last date. The new initial difference
is zero by induction. Domination by the original positive laws preserves
all preliminary estimates. With a fixed common denominator the formulas
are just $J=Au$, $Z=cu$ and $G=u$, with no centering or scalar error,
even for unequal masses. This proves equality of finite-dimensional
distributions, hence path laws.

## A point start in both coordinates

Take $a=d=1$, $X_0=Y_0=0$ and the product reference $q_t n_t$ of the
Gaussian price law and centered Gaussian factor law of variance $t$.
Choose an odd smooth compactly supported function $g$, set
$F_t(y)=\int_{-\infty}^y n_t(z)g(z)\,dz$, and use
$V=1+t^2\psi(t,x)g(y)$, $\rho=t\xi(t,x,y)$ with smooth spatially
compact perturbations on the closed strip chosen for positivity and a
strict correlation gap. Put $c=\rho\sqrt V$ and

$$
b=\frac{(\partial_{xx}+\partial_x)(q_t t^2\psi) F_t}{2q_t n_t}
  +\frac{\partial_x(c q_t n_t)}{q_t n_t}.
$$

Here $M_2=1$ by oddness. The forward equation holds by cancellation as
in the [entropy example](ENTROPY_SPLIT.md). The first quotient is regular
since $|F_t|/n_t\le C t$ by $|g(z)|\le C|z|$ and integration towards
the nearer infinite end. Its factor derivative is bounded by
$|g|+|y F_t/(tn_t)|$ on the fixed support. The time factors absorb
the Gaussian price derivatives. Thus the fixed-denominator coefficients
are bounded and uniformly spatially Lipschitz, with uniformly elliptic
covariance. The linear SDE realizes the displayed forward law by linear
forward uniqueness (equivalently, superposition and Lipschitz uniqueness).
The data satisfy the existence coefficient conditions with potential
and rate function $1+y^2$.

Let $\omega_0$ be a normalized Cauchy density and use
$s=(1-\tau)n_{\max(t,\tau)}+\tau\omega_0$ with $0<\tau<1/2$.
For each fixed $\tau$ this proxy has bounded log slopes and the required
weight growth. For $t\ge\tau$, $e^2=\int n_t^2/s-1\le\tau/(1-\tau)$.
For $0<t<\tau$, $e^2\le C/(\tau\sqrt t)$ by Gaussian integration
against $1/\omega_0$. Since $\omega=O(t^2)$, the required supremum
tends to zero with $\tau$. Hence any fixed finite contrast and strict
correlation gap are allowed in this family, even when the perturbations
start immediately. The actual density has unbounded logarithmic
derivatives and no initial factor density.

## A derivative-free sufficient condition

Suppose $(t,x)\mapsto r(t,x,\cdot)$ is uniformly continuous into
$L^2((1+y^2)dy)$ with relatively compact range. Then the approximation
error can be made arbitrarily small for bounded $\omega$. Indeed choose
a finite net of nonnegative smooth compactly supported probability
densities in that space (truncate, mollify, normalize, using continuity
of the mass functional by Cauchy-Schwarz). Pull back the distance tents
of twice the net radius to the parameter strip and divide by their sum.
The normalized weights are uniformly continuous, nonnegative and sum to
one, since the denominator is bounded below by the radius. Extend by
clamping the time coordinate and smooth the weights by a positive
convolution, preserving their sum. For sufficiently small smoothing,
the resulting convex mixture $s_0$ approximates $r$ uniformly within
any prescribed tolerance $\tau$ in the weighted norm. For
$s=(1-\tau)s_0+\tau\omega_0$ one has $w\le C(1+y^2)/\tau$ and bounded
log slopes for fixed $\tau$. The weighted norm of $r-s$ is $O(\tau)$
by uniform boundedness of the range, hence $e=O(\sqrt\tau)$ uniformly.
No positive lower envelope on the actual $r$ is required. This is a
sufficient regularity assumption, not a consequence established here
of the general existence bounds.
