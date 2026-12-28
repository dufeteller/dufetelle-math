# Vanishing intercept on the half-line

**Scope correction.** The [price moment obstruction](MOMENT_OBSTRUCTION.md) rules out this concentration hypothesis for autonomous full-support positive factors with independent noises and multiplier $V=y$, including the usual CIR case.

This comparison uses an additional conditional concentration assumption.
It allows the multiplier to vanish at the lower end and grow without bound
at the other. It does not derive concentration from the existence theorem.

## Statement

Take (H), point initial log price, a common initial law, and calibrated
solutions with common price density satisfying
$\int e^x q_t(x)^2\,dx\le C/\sqrt t$. Use independent driving Brownian
motions and $V=y$ on $(0,\infty)$ up to a common positive price and time
scale. The continuous positive factor has drift $b(t,y)$ and variance
$d(t,y)$ independent of price, uniformly Lipschitz in $y$, measurable
in time, of uniform linear growth, with $d$ uniformly positive on compact
factor subintervals. Assume for some $p>1$

$$
d(t,y)\le Cy,\qquad p d(t,y)-2yb(t,y)\le C y^2\qquad (0<y<1).
$$

For each solution require $\sup_t\mathbb E[Y_t^{-s}]<\infty$ for some
$s>p$. At almost every price section let $P_i$ be the conditional law,
$M_i$ its finite positive mean and $H_i(y)=\int_{(y,\infty)}z\,dP_i(z)/M_i$.
Use units in which the fixed split is one. Put
$w(y)=\max(y^{-2p},y^{2p})$ and $H_*(y)=1_{y<1}$.
For some $0\le r<1-1/p$ assume for both laws

$$
\int_0^\infty \frac{w(y)}{y}|H_i(y)-H_*(y)|^2\,dy\le p r^2
$$

uniformly almost everywhere. Then the two solutions have the same path
law. The fixed split can be changed by rescaling the factor once.

For a square-root factor $d=\sigma^2 y$, $b=m-ky$, with constant positive
$\sigma,m$, the boundary sign permits $1<p<\nu=2m/\sigma^2$.
This recovers the threshold for that sign only. Neither the inverse
moment nor the conditional concentration follows from the sign calculation.
In particular no unconditional Heston uniqueness assertion is made.
The result also applies after a fixed increasing smooth change of
factor variable onto the positive half-line if the transformed coefficients
and conditional laws meet these hypotheses.

[PowerTail.lean](../LSV/Calibration/Comparison/PowerTail.lean) checks the
two primitive estimates on compact intervals, the scalar reserve and
the conjugated diffusion and drift algebra. All stochastic arguments and
the limiting estimates below are outside Lean.

## Recovering the denominator and the section norms

For the tilted probability with tail $H$, write $F=1-H$. Tonelli gives
$1/M=\int_0^\infty F(y)y^{-2}\,dy$. The part below one is bounded by
$\sqrt p\,r/\sqrt{2p-2}$ by Cauchy-Schwarz, and the rest by one.
For $R>1$, monotonicity gives
$H(R)^2(R^{2p}-1)/(2p)\le p r^2$. Choose a common finite $R$ with
$H(R)\le1/2$. Then $1/M\ge1/(2R)$. Thus both denominators stay in a
fixed compact subinterval of $(0,\infty)$.

Write $U$ for the difference of the two upper joint tails per unit price,
and $J=a q_t(H_1-H_2)$. The hypothesis directly controls
$\int wJ^2/y\le C q_t^2$. Also $\int wy U^2\le C q_t^2$.
Indeed above one the ordinary upper tail is at most $M H(y)/y$.
Below one use equal masses and the ordinary lower tail

$$
P((0,y])=M\left(F(y)/y+\int_0^y F(z)z^{-2}\,dz\right).
$$

In $L^2(dy/y)$ below one put $f(y)=y^{-p}F(y)$. The second term after
multiplication by $y^{1-p}$ is $\int_0^1 t^{p-2}f(ty)\,dt$.
Dilation contracts this norm on $(0,1)$ for $0<t<1$, so Minkowski gives
the bound $\|f\|/(p-1)$. This proves the claimed integrability.

## Price coercivity

Set $E=\int wyU^2$, $D=\int U$, $P(y)=\int_0^y U$ and
$S(y)=\int_y^\infty U$. Cauchy-Schwarz gives $D^2\le E/p$ since
$\int (wy)^{-1}=1/p$. The price flux satisfies

$$
(M_1/a)J=yU+S-H_2 D
=yU-P\,1_{y<1}+S\,1_{y\ge1}+(H_*-H_2)D .
$$

On $(0,1)$, $p\int wUP\le\int wyU^2$ over this same interval.
In fact $p wUP+(p/2)(wP^2)'\le wyU^2$ by a square.
On $(1,\infty)$, $2wUS=-(wS^2)'+w'S^2$ gives a nonnegative integral.
The inner and outer endpoint products vanish since
$w(y)P(y)^2\le\int_0^y wzU(z)^2\,dz/(2p)$ below one and the analogous
upper bound holds for $S$ above one. The products are integrable since
the displayed flux identity puts the piecewise primitive in
$L^2(w\,dy/y)$. Finally
$|\int wU(H_*-H_2)|\le \sqrt{p E}\,r$. Hence

$$
\int w U J\ge (a/M_1)(1-1/p-r)E .
$$

## Weak equation and removal of the cutoffs

Use $u=e^{x/2}U$, $j=e^{x/2}J$, $R=(\partial_x+1/2)^{-1}$,
$v=Ru$, $A=-\partial_{xx}+1/4$. The joint weak equation gives
$2v_t=-A Rj+\partial_y(dv_y)-2b v_y$ locally on the factor interval
as in [boundary diffusion](BOUNDARY_DIFFUSION.md). At infinity the
integrability of the price flux follows from calibration. The initial
difference is zero. We have $\int wy u^2+\int wj^2/y<\infty$ in
space-time, and the same bounds after applying $R$.

A stronger lower-end estimate holds for $v$. Choose $p<s'<s$.
The target price has uniformly bounded positive exponential moments
of all orders by bounded target variance and point start. Hence
$\mathbb E[e^{X_t/2}1_{Y_t\le y}]\le C y^{s'}$ by Hölder and the
inverse moment. Equal price masses and convolution from $L^1_x$ to
$L^2_x$ by the kernel $1_{x>0}e^{-x/2}$ give
$\|v(t,\cdot,y)\|_2\le C y^{s'}$ below one. Thus
$\int_0^1 w\|v\|_2^2\,dy/y$ is integrable in time.

For clarity, first use smooth compact factor cutoffs. The identity
obtained by testing with $\chi^2 w v$ is justified locally as follows.
Mollify in the factor on a slightly larger compact subinterval. Write
the drift as $-2\partial_y(bv)+2b_yv$. The diffusion commutator
$(dv_y)_\epsilon-d(v_\epsilon)_y$ tends to zero locally in $L^2$
by the Lipschitz estimate and density argument of
[variable diffusion](VARIABLE_DIFFUSION.md). For fixed smoothing the
price Hilbert triple applies with zero distributional initial trace.
Testing first with a squared cutoff times the smoothed field bounds its
local factor derivative in $L^2$ by local ellipticity, Young's inequality
and the local square bounds on $u,j,v$. Thus the smoothed derivatives
converge strongly on smaller compact intervals. This justifies the
weighted identity by passage to the limit, including for the locally
Lipschitz weight at the split. The price term equals
$-\int\chi^2 w u j$ by $R^*AR=I$.

Put $h=\sqrt w\,v$ and $l=(\sqrt w)'/\sqrt w$. After spatial integration
by parts the factor contribution is the integral of

$$
-\chi^2 d h_y^2+\chi^2(d l^2+2bl+b_y)h^2
-2\chi\chi' d h(h_y-lh)+2\chi\chi' b h^2 .
$$

Only first derivatives of the continuous weight occur. Below one
$l=-p/y$, so the potential is bounded above by the boundary hypothesis.
Above one $l=p/y$ and linear growth suffices. Choose cutoffs changing
on $[\epsilon,2\epsilon]$ and $[N,2N]$ with $|\chi'|\le C/y$.
After absorbing half of the derivative dissipation, the remaining cutoff
errors are bounded by a constant times the integral of $h^2/y$ on
the lower annulus and $h^2$ on the upper annulus. Both vanish by the
preceding bounds. Discarding dissipation, passing to the limit and using
price coercivity gives $\|h(t)\|_2^2\le C\int_0^t\|h\|_2^2$ almost
everywhere. Gronwall gives equality of the joint laws at every date by
tail identification and weak continuity.

## Path law without unequal-mass lower tails

The singular weight makes restarting the nonlinear tail proof with
unequal masses inappropriate. Instead take the common denominator,
choosing a bounded positive Borel version in the bounds above (also off
the marginal support). Such changes have zero occupation time for both
solutions. The autonomous factor is a strong function of its initial
value and its Brownian motion by scalar pathwise uniqueness
(the squared difference of the square roots of the variances is at most
a constant times the distance) and weak existence. The price Brownian
motion remains Brownian after revealing the full factor Brownian path
and the initial state at time zero. Indeed future increments of the
Brownian pair are independent of the past and the two components are
independent. Disintegrate over these revealed variables, using the
martingale and quadratic variation identities at rational times with
localization. For almost every such realization the price solves the
scalar martingale problem with deterministic Borel variance
$A_t(x)=a(t,x)Y_t/M(t,x)$ and drift $-A_t(x)/2$. Its variance is bounded
above and below by positive constants depending on the fixed continuous
positive factor path.

Here is the scalar uniqueness argument. Conjugate the price law by
$e^{x/2}$ to obtain a finite measure $m$ satisfying
$2m_t=-A_{\rm op}(A_t m)$ with $A_{\rm op}=-\partial_{xx}+1/4$.
Its mass is uniformly bounded by the exponential supermartingale
estimate. Convolve in price with a nonnegative smooth compact probability
kernel and test against $A_{\rm op}^{-1}m_\epsilon$.
The initial energy is uniformly bounded since $R$ has a square-integrable
kernel. The pairing $\int m_\epsilon(A_t m)_\epsilon$ controls
$\|m_\epsilon\|_2^2$ times the lower variance bound. Thus $m$ has a
space-time square-integrable density by weak compactness. For two laws
with the same start, subtract the smoothed identities at the equation
level and test the difference. Strong convergence of both densities and
fluxes gives zero difference by positivity. These tests are valid since
convolution gives square-integrable spatial derivatives up to order two
with bounds depending on the smoothing radius. The same proof applies to
positive sublaws weighted by past cylinder indicators. Induction therefore
identifies the conditional price path law. Integrating over the common
initial and factor Brownian law identifies the joint path law.
