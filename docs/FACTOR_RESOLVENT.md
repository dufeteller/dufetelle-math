# Conditional measures instead of conditional densities

This is a derivative-free comparison for bounded uniformly elliptic
coefficients. The regularity of the reference is imposed in the space of
probability measures, including potential atoms at the initial date.
The argument uses a fixed **injective** smoothing of the signed law in
the factor. There is no limit in which a derivative of the reference
must remain bounded.

[FactorResolvent.lean](../LSV/Calibration/Comparison/FactorResolvent.lean)
checks the kernel and law translation inequalities, reciprocal weight
bound, weighted averaging estimate and combination of errors. The PDE
proof and approximation of the conditional laws below are analytical.
This note uses the [price resolvent estimates](REFERENCE_METRIC.md)
and [approximate reference](APPROXIMATE_REFERENCE.md).

## Statement

Take a point initial log price, common initial factor law with finite
second moment on the line, (H), and exact calibration to a common density
$\|q_t\|_\infty\le C/\sqrt t$. Use bounded drift $b$, bounded positive
factor variance $d$ and normalized multiplier $V$ both bounded away from
zero, and $|\rho|\le\kappa<1$. Assume $d$ uniformly Lipschitz in price
and factor, and $b,V,\rho$ uniformly Lipschitz in the factor. All time
dependence may be measurable.

Let $\mathcal N$ be the set of time-price pairs where $V$ is nonconstant
in the factor. Suppose one calibrated solution has conditional factor
laws $P_{t,x}$ on $\mathcal N$ with a version uniformly continuous in
the quadratic Wasserstein distance, with relatively compact range in
that distance. Equivalently for the argument, one may assume uniform
weak continuity in a metric for weak convergence, together with uniformly
vanishing second-moment tails. Null sections may be omitted. For instance
if $\mathcal N$ lies in a compact set, a continuous extension there in
quadratic Wasserstein distance suffices. No condition on the reference
kernel outside $\mathcal N$ is needed.

Then all calibrated weak solutions with the given data have the same
path law. There is no smallness threshold on the finite contrast, the
strict correlation gap, or the modulus of continuity of the kernel.
The kernel hypothesis has not been deduced from (H), (L), (C).

## Building a weight for a fixed smoothing scale

Write $W=1+y^2$, $B_l=(\partial_y+l)^{-1}$ and $K_l=lB_l$, convolution
by $k_l(y)=l e^{-ly}1_{y\ge0}$, $l\ge1$. For a probability $P$ put
$h_P=K_lP$. For every $a\ge0$,

$$
h_P(y)\ge e^{-la}h_P(y-a).
$$

For fixed $l$ the map $P\mapsto h_P$ is continuous into $L^2(W\,dy)$
under quadratic Wasserstein convergence. Indeed the translates
$k_l(\cdot-z)$ are continuous there in $z$ by local translation
continuity and exponential decay. Their squared norms are at most
$C_l(1+z^2)$. Couple converging laws with convergence of the coordinates
in $L^2$, and use uniform integrability of the squared norms and Jensen.
Thus on $\mathcal N$ the smoothed family has compact closure and is
uniformly continuous.

For any $\epsilon>0$ construct a probability density $s(t,x,y)$ with
globally Lipschitz logarithm, $1/s\le C_{l,\epsilon}W$, the same shift
inequality as $h_P$, and

$$
\sup_{\mathcal N}\|h_P-s\|_{L^2(1/s)}\le\epsilon .
$$

Here are details. Choose a finite $\tau$-net of the smoothed family
from its own values. For each center take the subset of $\mathcal N$
within $\tau$ of it, using a strict net. Thicken each subset by a
common radius $a_0>0$ so small that throughout its thickening inside
$\mathcal N$ the error is at most $2\tau$, by uniform continuity.
Use spatial and temporal Lipschitz weights
$(1-\operatorname{dist}(\cdot,E_i)/a_0)_+$ for these subsets $E_i$.
Add a fallback weight $(1-\sum_i w_i)_+$ and divide by the total.
The fallback is zero on $\mathcal N$. For each center approximate its
input probability in quadratic Wasserstein distance by smooth compactly
supported probability densities, so the smoothed center changes by at
most $\tau$. These new centers have the same shift bound and their
values and first derivatives are bounded by constants times $1/W$.
Use the Cauchy density $s_0=1/(\pi W)$ as fallback, then mix the whole
combination with $\tau s_0$ retaining coefficient $1-\tau$ on the
combination. The fallback obeys the shift bound since its absolute
logarithmic derivative is at most one. The resulting density has all
the claimed regularity, and the weighted error is $O_l(\sqrt\tau)$
since its $L^2(W)$ error is $O_l(\tau)$ and $s\ge\tau s_0$.
For empty $\mathcal N$ use $s=s_0$.

Put $w=1/s$. The one-sided shift implies
$w(y)e^{-la}\le w(y-a)$, hence $\|K_l\|_{L^2(w)}\le2$.
Indeed $K_l f$ is twice the average of $e^{-la/2}f(y-a)$ under the
exponential probability of rate $l/2$. Apply Jensen and translation.
This constant is independent of every regularity constant of the proxy.

## Flux errors

At fixed time and price let $u$ be the signed difference of the two
factor sections per unit price, $f=K_l u$, $h=K_l P_{t,x}$ and
$m=\int V\,du/M_2=q(z^2-1)$, where $M_i$ are the respective conditional
means and $z=\sqrt{M_1/M_2}$. The second law is the reference. Write
$A=aV/M_1$, $c=\rho\sqrt{Ad}$ and $G=f-ms$. For factor-Lipschitz $H$,

$$
K_l(Hu)=Hf-B_l(H_y f).
$$

This follows by applying $\partial_y+l$ and the product rule to the
bounded-variation primitive $f$, whose distributional derivative is
$l(u-f)$. The same identity holds for the probability $P$ with $h$.
The smoothed price and covariance differences therefore are

$$
\begin{aligned}
J_l&=A G-Am(h-s)-B_l(A_y f)+m B_l(A_y h),\\
Z_l&=cG+\frac{z}{1+z}mcs-\frac{mc}{1+z}(h-s)
       -B_l(c_y f)+\frac{m}{1+z}B_l(c_y h).
\end{aligned}
$$

When $m=0$ all terms containing $mh$ are zero. Since $\int J_l=0$
and $\int f=0$, one has $\int wfJ_l=\int wGJ_l$ and
$\|G\|_{w,y}^2=\|f\|_{w,y}^2+m^2$. The latter identity requires no
bound on the conditional density. Use $\|h\|_{w,y}\le1+\epsilon$
where $m\ne0$. All terms other than $AG$, $cG$ and the displayed
smooth correction have combined norm in $L^2(w\,dy)$ at most

$$
C\left(\epsilon+(2+\epsilon)/l\right)\|G\|_{w,y},
$$

with $C$ depending only on the coefficient bounds and factor Lipschitz
constants. In particular choose **first** $l$ large, **then** $\epsilon$
small, to make this error as small relative to the principal reserve
as needed. The derivative of the smooth correction costs at most
$C_{l,\epsilon}|m|$ in that norm. Its constant need not be small.

## Weak equation and dissipation

Use the price resolvent $R=(\partial_x+\lambda)^{-1}$,
$D=\partial_xR$ and $v=Rf$. The smoothed equation is

$$
2v_t=R(\partial_{xx}+\partial_x)J_l+
\partial_y\{R(d f_y)+R L_f+2D Z_l\},
\qquad
L_f=K_l(d_y f)-2bf+2B_l(b_y f).
$$

Indeed differentiating $K_l(du)=df-B_l(d_y f)$ cancels the undamped
$d_y f$ term. Thus $\|L_f\|_w\le C\|f\|_w$. Here $d f_y$ with a
measure derivative is well defined by spatial Lipschitz continuity,
and $R(d f_y)=d v_y-R(d_x v_y)$ in distributions. To justify the latter
first note that $v_y=l(Ru-v)$ is locally a measure; after the density
estimate below it belongs to weighted $L^2$. Its price derivative is
a measure locally by the inverse relation. The product rule follows
by smoothing the Lipschitz coefficient in price, passing locally by
uniform approximation for the measure term and dominated convergence
for its derivative against $v_y$.

For completeness $f,J_l,Z_l$ are square integrable in $W\,dt\,dx\,dy$.
They are bounded pointwise by $C_l q_t$ and their weighted first
integrals are controlled by the original second moments, uniformly
bounded by bounded coefficients. Use $\int_0^T\|q_t\|_\infty\,dt<\infty$.
For each positive law the marginal factor density $\nu_t$ belongs to
$L^2(W\,dt\,dy)$ by the scalar argument of the approximate reference
note. Disintegrate instead over that marginal. The price convolution
of a probability measure has $L^2_x$ norm bounded by the kernel norm,
so $\|Ru(t,\cdot,y)\|_2\le C_\lambda(\nu_{1,t}(y)+\nu_{2,t}(y))$.
This proves the assertion about $v_y$ without assuming joint densities.

Now $v,v_x,v_y$ are square integrable with weight $W$, and the displayed
equation has time derivative in the unweighted spatial $H^{-1}$ by
its divergence form. Its zero initial trace follows by applying the
two adjoint convolutions to tests in the weak equation up to time zero.
Their exponential kernels preserve Schwartz tests, for which the weak
equation follows by cutoff. Use the Hilbert triple identity first with
weight $\min(w,n)$, then pass to $w$ by dominated convergence at almost
every terminal time and in all products using the log slope bounds.
There is no singular initial energy of either individual law to estimate.

Set $X=\|\sqrt A G\|_w$, $Y=\|\sqrt d\,v_y\|_w$. The principal price
pairing is $X^2$ up to $C(\epsilon+(2+\epsilon)/l)X^2$ by recentering.
The factor diffusion gives $Y^2$ up to $C Y^2/\lambda$ and lower-order
terms as in the reference metric note. Take $\lambda$ large **after**
choosing the proxy. The derivative operator $D$ then contracts in
$L^2(w/d)$, so the principal mixed term costs at most
$2(\kappa+C(\epsilon+(2+\epsilon)/l))XY$.
The smooth correction is integrated by parts back onto its factor
derivative, costing $C_{l,\epsilon}\|v\|_w X$.
The $RL_f$ term costs $CXY/\lambda$ plus lower-order terms.
All remaining terms from the weight and price derivatives cost
$C_{l,\epsilon,\lambda}\|v\|_w(\|v\|_w+X+Y)$.
The strict gap thus gives after absorption

$$
\|v(t)\|_w^2+c_0\int_0^t(X^2+Y^2)\,ds
\le C_{l,\epsilon,\lambda}\int_0^t\|v\|_w^2\,ds .
$$

Gronwall and injectivity of both resolvents imply equality of the joint
laws at almost every date and hence every date. For cylinder induction
restart from zero difference of weighted laws using the fixed common
denominator. All marginal estimates hold by domination. Now $G=f$
and the only price and mixed errors are $-B_l(A_y f)$ and
$-B_l(c_y f)$. Recentering and zero mass are no longer needed.
The same inequality gives equality of the finite-dimensional laws,
hence equality of path laws.

For example, the point-start Gaussian product of the preceding note
has conditional laws $N(0,t)$ with a continuous extension to the Dirac
law at zero. The coupling by the same normal variable bounds their
quadratic Wasserstein distance by $|\sqrt t-\sqrt s|$. The present
comparison does not need a rate of decay for the oscillation of $V$
near time zero.
