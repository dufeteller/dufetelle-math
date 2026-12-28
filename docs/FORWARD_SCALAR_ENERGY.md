# Automatic forward similarity from scalar regularity alone

[The central Fisher estimate](CENTRAL_FISHER.md) derives the required scale bound from positive-time energy.

## Statement

In [the weighted forward entropy theorem](FORWARD_ENTROPY.md)
with fixed Borel $0<a\le v\le b<\infty$ and arbitrary initial
factor probability $\mu$, replace the joint flux derivative hypothesis
by either of the following conditions on positive time, locally on
compact time-price rectangles:

1. The weak spatial derivative of the scalar mean $M$ is in $L^2$.
2. The scalar mean $M$ has locally uniform vanishing parabolic mean
   oscillation.

Then every distributional solution of the frozen forward equation
equals the canonical profile of [the center law](FORWARD_CENTER.md).
No bound on these local norms as time decreases to zero is required.
The two conditions are alternatives. Neither is asserted here for
all distributional solutions.

## From scalar VMO to a spatial derivative

Use original time and price in this part. Denote by $F$ the conditional
level CDF, $G=\Phi(F)$ its tilt, and $q$ the positive smooth heat
density. Then $(qF)_t=(qG)_{xx}$ and $M=b-\int_a^b F$.
We first show that $F$ has locally uniform VMO in $E=L^2(a,b)$.
Otherwise rescale about offending shrinking cylinders and extract
a limit on the whole plane. The strong compactness argument of
[scalar dilation rigidity](SCALAR_DILATION.md) applies with primitive
derivative $q_n F_n$ and flux $q_n G_n$: both prefactors converge
uniformly on compact sets to the same positive constant, which
divides out of the product identity. Scalar VMO forces a constant
limiting mean, so the heat argument forces a constant level law,
contradicting strong convergence and the oscillation.

Here are details on passing from VMO to continuity, to avoid assuming
a priori that a moving metric can be differentiated. On a cylinder
of radius $r$ rescale to unit size and write $q_r$ for the rescaled
density. For any constant level CDF $C$ and $J=\Phi(C)$ use the
primitive pair
$$
 U_x=q_r(F-C),\qquad U_t=[q_r(G-J)]_x .
$$
It exists because $q_r$ solves the scalar heat equation. The constant
metric estimate of [the excess proof](FROZEN_EXCESS.md) is unchanged:
both factors in the pairing acquire $q_r$, bounded above and below.
For another slope $C'$ the comparison primitive to subtract is
$(C'-C)Q_r$ plus a constant, where $(Q_r)_x=q_r$,
$(Q_r)_t=(q_r)_x$. On compact interior sets $q_r$ differs from its
central value $q_c$ by at most $Cr$ on the unit box.

Set $C$ to the average and $e$ to the root mean square excess there.
For $e>0$ the normalized primitive $W=U/e$ (centered as in the
excess proof) still has uniformly bounded $L^2$ norm and gradient.
Its constant-coefficient defect is the derivative of a remainder
of $L^1$ norm at most $C_0 e$, since
$q_r(G-J)=A_J U_x/M$. Use the same past mollifier of radius
$\delta$. On a box of radius $\rho<1/4$ the Taylor approximation
has error in $L^2$ at most
$C\delta+C\rho^{7/2}(1+C_\delta e)$.
If $p$ is the slope of the smoothed primitive at the top center,
take $C'=C+ep/\bar q_r$, where $\bar q_r$ is the mollified density
there. This is a probability CDF by positive averaging.
Replacing the linear Taylor term by
$p(Q_r-Q_r(0,0))/\bar q_r$ costs at most $C_\delta r\rho^{5/2}$
in $L^2$, by $|p|\le C_\delta$, the spatial bound on $q_r-q_c$
and $|(Q_r)_t|\le Cr$. The affine estimate therefore bounds the
excess ratio at $\rho/2$ by
$$
 C[\delta\rho^{-5/2}+\rho(1+C_\delta e)+C_\delta r].
$$
Choose $\rho$, then $\delta$, then the maximal $e,r$ small.
The ratio is at most one half, uniformly on compact sets. The
zero-excess case is immediate. VMO starts this iteration at every
sufficiently small radius. The geometric decay gives a continuous
representative of $F$ by telescoping averages on nested boxes and
comparing overlapping boxes of comparable sizes.

Finally fix a small box where $F$ stays close to a constant $C$.
The fixed metric $B_J$ is coercive on every secant there by norm
continuity of $A_{\Phi(F)}$ and the strict Lyapunov identity.
Use the spatial primitive $\int_x^{x+h}q F$ and flux difference
$\Delta_h(qG)$. In the pairing the leading terms are
$q\Delta_h F,q\Delta_h G$. The remaining terms have norm $O(h)$
since $q$ is smooth. Thus the pairing is bounded below by
$c\|\Delta_h F\|^2-C h^2$. The cutoff energy argument of
[the level estimate](LEVEL_METRIC.md) gives
$\int\|\Delta_h F\|^2\le C h^2$ on the smaller box. This yields
$F_x$ and hence $M_x$ locally in $L^2$. Only the scalar implication
is used below.

## A commutator with only one scalar derivative

Return to similarity coordinates and notation of the entropy proof.
The spatial derivative assumption is unchanged on compact rectangles.
Let $B=1/M$ and take a nonnegative smooth spatial convolution
$\varphi_\epsilon$ supported on $[-\epsilon,\epsilon]$, of unit mass,
with $\int|\varphi'|^2/\varphi<\infty$ for the unscaled kernel
(use a squared bump). Subscript $\epsilon$ denotes convolution.
Define
$$
 B^\epsilon=q_\epsilon/(Mq)_\epsilon,\quad
 H^\epsilon=v B^\epsilon p_\epsilon,\quad
 j^\epsilon=(H^\epsilon)_z+zp_\epsilon/2,\quad
 R_\epsilon=j_\epsilon-j^\epsilon .
$$
The true mollified flux has $\int j_\epsilon d\mu=0$ and
$(p_\epsilon)_\tau=\partial_z j_\epsilon$.
We claim on every compact rectangle
$$
 \int |R_\epsilon|^2/p_\epsilon\,d\mu\,dz\,d\tau\longrightarrow0 .
$$
All zero denominators here have zero numerator. The drift commutator
is bounded by $\epsilon p_\epsilon/2$. After division by $v$ the
other error is
$$
 \int\varphi_\epsilon'(z-u)(B(u)-B^\epsilon(z))p(u,y)du
       -(B^\epsilon)_z(z)p_\epsilon(z,y).
$$
Write $A_\epsilon$ for the average of $|B_z|^2$ on the spatial
interval of radius $\epsilon$. Since $B^\epsilon$ is an average
of $B$ with positive weights $Mq$, the spatial Sobolev bound gives
$|B(u)-B^\epsilon(z)|\le 2\epsilon\sqrt{A_\epsilon}$ there.
The quotient rule also gives $|(B^\epsilon)_z|\le C\sqrt{A_\epsilon}$
by differentiating the quotient of convolutions and using that
$Mq$ is bounded above and below locally. Cauchy-Schwarz shows the
squared error divided by $p_\epsilon$ is at most
$C A_\epsilon$ times the local unweighted spatial average of $p$:
use $|\varphi_\epsilon'|^2/\varphi_\epsilon\le C\epsilon^{-3}$
for the squared smooth bump. These products are uniformly integrable.
Indeed $A_\epsilon$ converges in local $L^1$ and the factor integral
of the other average is bounded by the local supremum of $q$.
Truncate $A_\epsilon$ first and use local $L^1$ convergence of the
averages of $p$ for the remaining part.

At a spatial differentiability point of $B$ and Lebesgue point of
$p$ and $B_z$, expand $B(u)$ to first order. The constant offset
$B(z)-B^\epsilon(z)=O(\epsilon)$ pairs with a kernel of integral
zero against $p(u)-p(z)$, giving $o(1)$. The linear term tends to
$B_z(z)p(z)$ since $\int -s\varphi_\epsilon'(s)ds=1$.
Also $(B^\epsilon)_z\to B_z$ by the quotient rule.
Where $p(z,y)=0$ the preceding square bound tends to zero directly.
Vitali proves the claim. The density $p$ used here exists by the
unit-interval resolvent argument of the entropy note, independent of
any joint derivative hypothesis.

## Entropy through approximate fluxes

Use the regularized perspective of that proof at $p_\epsilon$,
with $q_\epsilon$ and reference probability $K/q$, equivalently
reference flux $K q_\epsilon/q$. For fixed $\epsilon$ the spatial
convolutions and derivatives are bounded on compact price strips
uniformly in the factor because each conditional price law has mass
one. The weak time equation also bounds the mollified time derivative
there. The chain rule and the limit in the logarithmic regularization
are therefore valid as before, pairing against the **true**
$j_\epsilon$. More explicitly, on the positive set
$$
 \partial_z\log\frac{H^\epsilon}{K q_\epsilon/q}
 =\frac{j^\epsilon}{H^\epsilon}
 +\frac{z(M_*-1/B^\epsilon)}{2v}
 +\partial_z\log(q/q_\epsilon).
$$
The middle term cancels against $v j_\epsilon$. The last term
is uniformly $o(1)$ on compact strips. For fixed $\epsilon$,
$|j_\epsilon|^2/p_\epsilon$ and $|j^\epsilon|^2/p_\epsilon$
are locally integrable by the kernel square bound and boundedness
of $B$. Hence division on the positive set is justified by
Cauchy-Schwarz and restriction to that set, since both fluxes
vanish elsewhere. The derivative of the regularization correction
vanishes as in the previous proof. On a squared cutoff the product
$j_\epsilon j^\epsilon/H^\epsilon$ retains a fixed fraction of
$j_\epsilon^2/H^\epsilon$ with a loss $C R_\epsilon^2/p_\epsilon$.
The logarithmic cutoff error is absorbed as before. Take $\epsilon$
to zero first. On compact strips the integrals of
$H^\epsilon|\log(H^\epsilon q/(Kq_\epsilon))|^2$ converge by local
strong $L^2$ convergence of $p_\epsilon$ and uniform integrability.
The endpoints converge at common Lebesgue times. Lower semicontinuity
of the action follows by testing the dual formula
$\int v j^2/H=\sup_\xi\int v(2j\xi-H\xi^2)$
against bounded smooth compact tests in the price and time variables
with bounded measurable factor dependence. Equivalently the uniform
action bound represents the limiting distribution $j$ by an
$L^2(H\,d\tau dz d\mu)$ density times $H$, by Hilbert duality.
Then exhaust the price line with the same tail bound as before.

This gives $E(\tau_2)+c\int D\le E(\tau_1)$ for some $c>0$.
The zero-dissipation argument only uses spatial absolute continuity
in $L^1$ at the selected times, now supplied by $H_z=j-zp/2$.
The rest of the entropy proof therefore identifies the unique
similarity profile under either scalar hypothesis.

## Application to central dilations of the calibrated model

Take target (H), bounded factor drift and diffusion and bounded
normalized $V$ uniformly away from zero, continuous at $(0,x_0,y)$
for every $y$. Take any common initial factor law $\mu$ on the line
and a point initial price. No inverse-moment VMO at zero is assumed.
For the solution under study suppose for every $0<c<C$ and $R<\infty$,
with $M_{\rm orig}=E[V\mid X]$,
$$
 \int_{c r^2}^{C r^2}\int_{|x-x_0|\le Rr}
 |\partial_x M_{\rm orig}|^2 dx\,dt\le C_{c,C,R} r
$$
for all small $r$. Then the joint central dilations converge to the
canonical forward profile, with frozen multiplier $v(y)=V(0,x_0,y)$.
The convergence here is local in positive scaled time and bounded
scaled price, in measure for conditional narrow convergence and in
every finite local $L^p$ for bounded continuous factor averages.

Indeed set $s=r^{-2}\int_0^t a(u,x_0)/2\,du$, $z=(x-x_0)/r$.
The [transition estimate](FULL_TARGET_WINGS.md) gives local uniform
convergence of the rescaled price density to $g_{2s}(z)$ away from
$s=0$. The linear remainders for smooth compact factor tests in
[the conditional compactness argument](INVERSE_MOMENT_COMPACTNESS.md)
still vanish. Uniform conditional tails can be replaced in this
particular blow-up by averaged tightness: over any compact scaled
box the integral of the conditional tail is bounded by a constant
times the supremum of the unconditional tail over the corresponding
times, since the rescaled price density is bounded below there.
This tends uniformly to zero as the tail threshold grows by path
continuity. For precision take Young measures on probabilities
on the compactified line $[-\infty,\infty]$. Continuous tail cutoffs
and the averaged bound exclude endpoint mass almost surely.
Truncating in the factor thus permits all replacements of $V$ by
$v$ in local $L^1$, hence in finite $L^p$ by boundedness. The
covariance and partition proof is unchanged. The limiting factor
marginal is $\mu$ by path continuity and the uniform Gaussian price
tail, testing first on compact time intervals. The limiting mean
has locally square integrable spatial derivative by weak compactness,
the displayed scale estimate and bounded clock distortion.
The theorem above identifies every subsequential limit with the
same profile, giving the stated convergence.

This estimate is an additional condition. Matching the central
dilations does not by itself establish equality at positive times
or uniqueness of the original path law.
