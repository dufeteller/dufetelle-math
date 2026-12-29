# Automatic conditional translation bounds at the price tail scale

## Statement

Let the reference joint diffusion on the plane start at a point.
Assume bounded drift and bounded uniformly elliptic covariance,
measurable in time and uniformly Lipschitz in space. In the bounded
elliptic calibrated setting these spatial covariance bounds follow
from the primitive bounds and ordinary uniform first Wasserstein
Lipschitz continuity of the reference factor sections $R(t,x)$:
the conditional mean of a bounded Lipschitz multiplier is then
Lipschitz in price and bounded away from zero. Keep that transport
hypothesis and (H). Assume the scalar price density $q$ has
$$
 \log\int q(t,x)\exp(\lambda t|\partial_x\log q(t,x)|^2)\,dx
 \le L(t)
$$
with bounded dyadic first averages of $L\ge0$. This follows by
Jensen from the global reference score input of
[conditional score comparison](CONDITIONAL_SCORE_IN_PROBABILITY.md).
Use the positive-strip density regularity there.

Put $h=h(t,x)=t/(1+|x-x_0|)$. For every fixed $K$, outside
dates of vanishing fraction on shrinking dyadic slabs,
$$
 \sup_x\sup_{|z|\le Kh}
 \left(\|R(t,x,\cdot+z)-R(t,x,\cdot)\|_1+
 \|R(t,x+z,\cdot)-R(t,x,\cdot)\|_1\right)\to0. \tag{1}
$$
This is a finite translation result, with no bound assumed on
conditional derivatives. We give a separate sufficient condition
for passing to the derivatives below.

## 1. Scalar normalization for the last interval

Use dates with $L(t)\le t^{-1/2}$, discarding a vanishing slab
fraction by Markov's inequality. Uniformly at such dates,
$$
 q(t,x+z)/q(t,x)\le C\exp(C|z|/h+C z^2/t). \tag{2}
$$
Indeed for $d=|z|>0$ the Gaussian lower bound along the segment
gives
$$
 \int_{\rm segment}\exp(\lambda t|\partial_x\log q|^2)
 \le C\sqrt t\exp(L(t)+C(|x-x_0|+d)^2/t).
$$
Apply Jensen on the segment and Cauchy-Schwarz to the change in
log density. The logarithmic term costs at most a constant since
$(d/\sqrt t)\sqrt{\log_+(C\sqrt t/d)}$ is bounded, and the other
terms cost at most $C d/h+C d^2/t$. This proves (2).

Fix any $A\ge1$ and let $u=A h^2$. For small enough $t$ this
is less than $t/2$ uniformly. For every fixed $c>0$,
$$
 \int q(t-u,w)u^{-1/2}e^{-c(w-x)^2/u}\,dw\le C_{A,c}q(t,x). \tag{3}
$$
To see this use a Gaussian lower transition bound from $t-u$
to $t+B u$, with fixed $B$ large enough to dominate the displayed
kernel up to a constant. Then bound $q(t+B u,x)$ by convolving
$q(t,\cdot)$ with the Gaussian upper transition kernel.
Inequality (2) makes the ratio bounded after scaling by $\sqrt u$,
since $u/t\le At$ and $\sqrt u/h=\sqrt A$.
All price transitions here are for the scalar calibrated marginal,
not transitions of the price conditional on the factor.

## 2. A Gaussian mixture in factor

For completeness the joint kernel from $w\in\mathbb R^2$ over
duration $u$ differs from the centered displacement Gaussian with
covariance $\int_{t-u}^t a_{\rm joint}(s,w)\,ds$ by at most
$$
 C\sqrt u\,u^{-1}\exp(-c|w-w'|^2/u) \tag{4}
$$
at terminal point $w'$. Indeed freeze first at $w'$ and use the
backward Gaussian kernel as a test against the actual transition.
The generator difference acting on that kernel over remaining
duration $v$ is bounded by $C v^{-1/2}$ times a wider normalized
Gaussian: bounded drift costs one derivative, and the Lipschitz
covariance difference supplies one distance against two derivatives.
Convolution with the joint Gaussian upper bound and integration
of $v^{-1/2}$ give (4). The upper bound applies in divergence
form since spatial derivatives of the covariance are bounded.
The testing can be stopped before the terminal time and passed
to the limit against compact continuous terminal functions:
the frozen kernels form an approximate identity, as seen by
freezing instead at the integration starting point with $O(\sqrt v)$
integrated error. The same change of freezing point at duration
$u$ costs (4) by differentiating the Gaussian in its normalized
covariance and absorbing the polynomial into a wider Gaussian.
Only measurability in time is used.

Mix these starting-point Gaussians against the joint law at $t-u$.
At price $x$, integration of the absolute error in terminal factor
is at most $C_A\sqrt u\,q(t,x)$ by (3). Thus after normalization
the actual conditional section differs in $L^1$ by at most
$2C_A\sqrt u$ from the normalized Gaussian mixture section.
This latter section is a mixture of one-dimensional Gaussians
of variances at least $c u$ by the Schur complement and uniform
ellipticity. Its translation by $z$ costs at most $C|z|/\sqrt u$
in $L^1$. Consequently the limsup of the first term of (1)
is at most $CK/\sqrt A$, with $C$ independent of $A$.
Send $A$ to infinity after taking the small-time limit.

For the price translation smooth both factor sections with the
same smooth compact probability kernel at scale $M h(t,x)$.
For fixed $M$ the two smoothing errors vanish by the first part,
since the two $h$ values are comparable for $|z|\le Kh$.
The smoothed densities differ in $L^1$ by at most
$C W_1(R(t,x),R(t,x+z))/(M h)\le CK/M$ by coupling.
Send $M$ to infinity. This proves (1).

## 3. A conditional derivative consequence

In the comparison setting of
[conditional score in probability](CONDITIONAL_SCORE_IN_PROBABILITY.md)
replace its local score assumption by the additional regularity test
$$
 \sup_x h(t,x)^2\int (|R_{xx}|+|R_{yy}|)(t,x,y)\,dy\le C_0 . \tag{5}
$$
It suffices that the left side be bounded in measure on shrinking
slabs. Under this test, both joint laws and trajectory laws agree.

Indeed at dates with the bound, take difference quotients at step
$\delta h$ in each variable. Taylor's integral remainder and
comparability of nearby scales give
$$
 h\int(|R_x|+|R_y|)\,dy
 \le \delta^{-1}\{\text{two translation errors in (1)}\}
      +C C_0\delta .
$$
First take the small-time limit, then send $\delta$ to zero.
For boundedness in measure first fix an arbitrarily small allowed
fraction of bad dates and its corresponding $C_0$.
Markov's inequality under $R$ now gives the required score test
since $h^{-1}\le t^{-4/3}+|x-x_0|/t$. The linked entropy argument
proves equality at each date and the separate strip comparison
identifies the trajectory laws.

The kernel estimate controls translations, not the derivatives of
its error. Condition (5) has not been inferred from (H), (L), (C).
Neither the translation theorem nor the conditional comparison
has been checked in Lean.

[Averaged gradients](AVERAGED_CONDITIONAL_GRADIENTS.md) uses local parabolic estimates instead of a second derivative test.
