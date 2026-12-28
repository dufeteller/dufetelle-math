# Replacing the pointwise price slope by a displacement estimate

[The hitting-time argument](PRICE_TAIL_H.md) covers the full price hypothesis with a stronger moment gradient assumption.

## Conditional theorem

In [first moment balance](WING_BALANCE.md) remove the lower bound on
$|(\log q)_x|$. Keep the other assumptions, including the spatial
gradient bound on the two conditional moments with $\gamma<1/2$.
The conclusion still holds for
$$
 a(t,x)=a_0(t)b(x)
$$
with bounded uniformly positive factors, measurable $a_0$ and
Lipschitz $b$. More generally it holds under the following condition
on the calibrated marginal only, stated on a sufficiently short initial
time interval. Beyond this interval keep (H).

There are increasing uniformly bi-Lipschitz maps $\Phi_t$ with
$\Phi_t(x_0)=0$ and a coupling at each time with
$$
 |\Phi_t(X_t)-G_t|\le C t^\alpha,\qquad
 G_t\sim N(0,A_t),\quad c t\le A_t\le C t,\quad\alpha>\gamma .
$$
No simultaneous path coupling is needed. This is an extra condition
in the general case. A nonseparable example is given below.

## Obtaining the displacement from coefficients

Use the calibrated scalar marginal SDE with variance $a$ and drift
$-a/2$. For the separable case take
$\Phi(x)=\int_{x_0}^x b(u)^{-1/2}du$. Itô's formula gives stochastic
term $\int_0^t\sqrt{a_0(s)}dW_s$ and drift bounded by a constant
since $\Phi'$ is bounded and Lipschitz. This formula follows also by
spatial mollification: second derivatives are bounded and converge
a.e., and the positive-time marginal has a density. Thus the error
is $O(t)$.

For another sufficient case let $a=a_0(t)b(t,x)$ with the same
uniform bounds and spatial Lipschitz control. Suppose the corresponding
primitive $\Phi_t$ is $C^{1,2}$ for positive times and
$\int_0^t\sup_x|\partial_s\Phi_s(x)|ds\le Ct^\alpha$.
Itô from positive times and continuity at the initial point give
the assertion with exponent $\min(1,\alpha)$, since the maps are
uniformly Lipschitz and vanish at $x_0$. This includes
$b(t,x)=b_0(x)+t^\alpha b_1(x)$ with smooth bounded spatial
profiles of bounded first derivative, $b_1$ compactly supported,
and uniform positivity. This verifies only the price condition.

## Two interval masses imply integrated slope

Fix a slab $s<t<2s$ and put $\delta=s^\nu$ with
$\nu=\min(\alpha,1/2)>\gamma$. Use either side of the starting
price and the outward coordinate $u=|x-x_0|$ there. In this coordinate
the absolute transformed price is increasing, with increments between
$c_0$ and $C_0$ times the increments of $u$. Use the corresponding
sign of $G_t$. The displacement error is at most $K\delta$.

In any block $[l,l+4h]$ contained in $[R,2R]$, $R\ge a_*>0$,
take $h=M\delta$ with $c_0 M\ge 4K+1$. The first and last
subintervals of length $h$ have the following probability comparison.
Shrink the transformed first interval by $K\delta$ at both ends
and enlarge the transformed last interval by that amount. The
first Gaussian probability is a lower bound for the first price
mass and the last Gaussian probability an upper bound for the
last price mass. The two transformed lengths have ratio bounded
below by a positive constant. The gap is at least $c_0 h$, and
all endpoints are at least $c_0 R$. Gaussian density comparison
therefore gives
$$
 \log\frac{\Pr(\text{first price interval})}
               {\Pr(\text{last price interval})}
 \ge cRh/s-C\ge c'Rh/s
$$
uniformly at small $s$. Both price intervals have the same length.
Choose a point in the first with density at least its average and
a point in the last with density at most its average. By the
fundamental theorem for $\log q$ and Cauchy-Schwarz, on every block
$$
 \int_{\rm block}\ell^2 dx\ge c R^2 h/s^2,\qquad \ell=(\log q)_x .
$$
This allows zeros of the price score and does not differentiate the
coupling or assume any pointwise Gaussian density comparison.

## Using the moment balance without a pointwise lower slope

Write $D=w-n\ge0$. Before the lower slope is used, the balance
and integrated upper estimate of first moment balance give
$$
 \int_s^{2s}\int_{R\le |x-x_0|\le2R} \ell^2 D\,dxdt
 \le C_{a_*}s^{-\gamma} R^2 .
$$
Indeed the good term is $\ell\beta D\ge c\ell^2 D-CD$ and all
cutoff and drift costs in that argument are independent of any
lower estimate. At each time and on each connected half-annulus,
choose a block of length $4h$ containing a maximizer of $D$,
using an inward block at endpoints. Such a block fits for all
small $s$ uniformly in $R\ge a_*$. Throughout it
$D\ge\sup D-C s^{-\gamma}h$ by the moment gradient bound.
Multiplying the positive part of this lower bound by the block
score estimate and using the whole annular integral gives
$$
 \sup D\le C s^{-\gamma}h+
 \frac{Cs^2}{R^2 h}\int_{\rm annulus}\ell^2D\,dx .
$$
No measurable choice of maximizer is needed in this inequality.
The time average of the supremum is consequently at most
$C(s^{\nu-\gamma}+s^{1-\gamma-\nu})$, tending to zero with a
positive power. Summing over the logarithmic number of annuli
in [the moving cutoff](WING_MOMENTS.md) preserves convergence and
proves the required variance test. The previous comparison then
gives equality at all dates and on continuous trajectory space.

This argument leaves the moment-gradient and reference-score
hypotheses in place. General (H) does not give the required time
regularity of the displayed primitive by this calculation.
