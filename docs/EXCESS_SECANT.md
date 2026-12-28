# Recovering the conditional variance from two dates of linear excess

## Statement

Use the bounded smooth-multiplier, reference score and strip
hypotheses of [peak duration](PEAK_DURATION.md), dropping spatial
equicontinuity of the first moment. Keep the full target (H).
On either outward ray let $X$ be the oriented log price displacement,
$q$ its density, $n$ the reference conditional mean and
$D=\operatorname{Var}(V\mid X)/n$. Form two price integrals
$$
 C(t,x)=\int_x^\infty(z-x)q(t,z)\,dz,\qquad
 B(t,x)=\int_x^\infty(z-x)n(t,z)q(t,z)\,dz .
$$
For each $a_*>0$ and all sufficiently small $s$, there is a set
of starts in $[s,2s]$ of relative measure at least $1-O(s)$
on which the following holds simultaneously for all $x\ge a_*$
and both orientations. Put $\ell=t/(1+x)$. For every
$0<\tau\le\tau_0$ and $0<h\le\tau\ell^2$, the forward difference
$\Delta C=C(t+h,x)-C(t,x)$ is positive and
$$
 \left|\frac{\Delta B}{\Delta C}-n(t,x)-D(t,x)\right|
 \le C_{a_*}(\tau^{1/3}+s).
 \tag{1}
$$
This recovers the variance using only one-time price and first
moment data. It requires neither a derivative of the mean nor
the one-sided spatial test from [scalar forecasts](ONE_SIDED_FORECAST.md).
It does not prove that the recovered variance vanishes.

## Uniform control at exceptional dates

Call dates $v$ with reference score logarithm at most $1/v$ good.
In $[s,3s]$ the bad dates have measure $O(s^3)$ by the dyadic
second moment assumption. Remove bad starts and starts where
the one-sided maximal average of the indicator of these bad dates
exceeds $s$. The weak $(1,1)$ maximal inequality costs $O(s^2)$
in length (one-sided averages are bounded by twice centered ones).
Every remaining start has bad fraction at most $s$ on **every**
forward interval up to $3s$. This is important because there is
no common positive lower bound on $h$.

Write $q_0=q(t,x)$. At these starts
$$
 q(v,z)\le C q_0 \quad
 (t\le v\le t+\tau_0\ell^2,\ |z-x|\le\ell).
 \tag{2}
$$
Here even bad intermediate dates are allowed. To justify this,
tilt the scalar Brownian motion over duration $r=v-t>0$
by the exponential martingale with integrand $\lambda\sigma$,
where $\sigma$ is the scalar volatility. The price marginal is
that of this scalar diffusion, independently of whether the
original price is Markov. The new drift is bounded by
$C(1+|\lambda|)$. Applying [endpoint smoothing](LINEAR_EXCESS.md)
on the last $\min(r,c/(1+|\lambda|)^2)$ units under the tilt,
then bounding the inverse likelihood by the endpoint displacement,
bounded original drift and quadratic variation rate, gives the
transition density bound from $y$ to $z$
$$
 C(r^{-1/2}+1+|\lambda|)
 \exp(-\lambda(z-y)+C|\lambda|r+C\lambda^2r).
$$
Optimize with $\lambda=c'(z-y)/r$ for small fixed $c'>0$,
absorbing the polynomial in a slightly weaker Gaussian exponent.
One may first use rational tilts and then take the infimum.
For $|y-x|\le x/2$ the good-start log density comparison of
[ray duration](RAY_DURATION.md) gives
$q(t,y)\le C q_0\exp(C|y-x|/\ell)$. Convolution with the
Gaussian upper bound costs $Cq_0$ since $\sqrt r\le\ell$ and
$|z-x|\le\ell$. The remaining part costs at most
$Cr^{-1/2}\exp(-c x^2/r)$, negligible relative to
$q_0\ge c\exp(-C(1+x)^2/t)$ by the reference lower bound.
This proves (2), using continuous density versions.

## Short-time persistence at the threshold

Put $b=\max(\tau^{1/3},4s)$, with $\tau_0,s$ sufficiently small.
For $j=0,1,2$ integrate the joint law against $V^j$ times a
smooth nonnegative bump of integral one in scaled coordinates
$(X-x)/(b\ell)$, supported in $[-1,1]$. Divide the result by
$b\ell$. By Itô and (2) these normalized integrals change by
at most $Cq_0 h/(b\ell)^2\le Cq_0 b$ up to $t+h$.
At any good date in the interval they differ from the respective
point values $q$, $qn$, $qE[V^2\mid X=x]$ by at most $Cq_0 b$.
Indeed the spatial oscillation of the log density and both
conditional moments on that window is $O(b)$ by the averaged
score estimate in [peak width](PEAK_WIDTH.md). Its minimum
interval length $v^2/(1+x)$ is at most $b\ell$ since
$v\le t+t^2$ and $t\le2s$. Use (2) to pass from log density to
density. This proves at all such good dates
$$
 |q(v,x)/q_0-1|+|n(v,x)-n(t,x)|+|D(v,x)-D(t,x)|\le Cb .
$$
Here $q(v,x)\ge q_0/2$ follows first for small $b$, and the
multiplier has a fixed positive lower bound.

## The ratio of increments

Use the [linear excess identities](LINEAR_EXCESS.md) at the
fixed threshold, writing $P=aq/2$ and $w=n+D$. They read
$C'=P+O(Q)$ and $B'=Pw+O(Q)$, with $Q$ the tail probability.
Mills gives $Q\le Cs q$ on this interval. In particular
$\Delta C\ge c h q_0$ by ellipticity and the good fraction.
In $\Delta B-w(t,x)\Delta C$ the good dates cost at most
$C(b+s) h q_0$ by persistence. The bad dates cost $Cs h q_0$
by (2), boundedness and their fraction. Division proves (1).
All time identities may first be taken at countably many
thresholds and extended after integration by spatial continuity
and local domination on positive strips.

## Consequence for comparison

For example take $h=t^2\ell^2$. The positive part of
$\Delta B/\Delta C-n(t,x)$ truncated at one (set it to one
if the denominator is nonpositive) differs from $\min(1,D)$
uniformly on the retained starts by $O(s^{2/3})$. On removed
starts the clipped error is at most one. Hence the dyadic
average of the absolute difference of the spatial suprema
tends to zero, and so does its logarithmic average by summation.
The same is true with any measurable choice of smaller positive
steps for which the suprema are measurable. With the remaining
hypotheses of [averaged variance](AVERAGED_VARIANCE.md), vanishing
logarithmic average of this clipped two-date test on each ray
is equivalent to its variance condition since $n$ is bounded
above and below and $D$ is bounded. It therefore suffices for
equality at every date and then on trajectory space.

This is an analytical reduction. It is not a Lean certification
or a derivation of the two-date test from the primitive assumptions.

[Exponential occupation along weighted thresholds](THRESHOLD_OCCUPATION.md) integrates the variance term without differentiating the conditional mean.
