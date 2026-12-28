# A uniform price tail-to-density bound and a linear excess clock

[Exponential price tilts](TILTED_WINGS.md) give an integrated estimate without moment regularity for separable targets.

## Results

Under (H) alone, in either outward coordinate $l$ and for every
$a_*>0$, the calibrated price marginal satisfies
$$
 Q_t(l)=\Pr(e(X_t-x_0)>l)\le C_{a_*}t\,q(t,x_0+el),
 \qquad l\ge a_*,\quad e=\pm1 ,
$$
for small times, a.e. in $l$. Use the continuous density version
where available. No spatial derivative of the target beyond its
Lipschitz bound and no time continuity are required.

As an application take the solution and model hypotheses of
[the integrated clock](EXCESS_AVERAGE.md), without its extra
compactness or oscillation assumptions. At a fixed outward threshold
it suffices that the reference mean $n$ has **vanishing upward
spatial increments** over every outward distance $O(t)$ there.
Then the dyadic time average of the conditional variance at that
threshold tends to zero. No spatial modulus of the second moment
is used. A sufficient condition for upgrading this to path uniqueness
is given at the end. The fixed-threshold assertion alone does not
imply that upgrade.

## Elementary endpoint smoothing estimate

We give details since a small probability error in a tail bound
cannot simply be differentiated. Consider a one-dimensional diffusion
with uniformly elliptic bounded spatially Lipschitz variance $a$
and drift bounded by $B$. For any initial law and small duration $h$
with $(1+B)\sqrt h\le c$ for sufficiently small structural $c$,
the terminal density is bounded by $C/\sqrt h$.

Write $g_v$ for the centered normal density of variance $v$.
For $\delta>0$ put
$S_\delta(t)=\sup_y E[g_\delta(X_t-y)]$.
For fixed $t,y$ apply Itô at time $s\le t$ to
$g_{\delta+\int_s^t a(r,y)dr}(X_s-y)$.
Time dependence is absolutely continuous and the formula follows
also by approximating the deterministic variance integral.
The drift and diffusion errors in absolute value are bounded by
$$
 C(1+B)(\delta+t-s)^{-1/2}
 g_{C_0(\delta+t-s)}(X_s-y).
$$
Indeed $|a(s,X_s)-a(s,y)|\le C|X_s-y|$ offsets one derivative.
Take $C_0\ge1$. Gaussian convolution bounds the expectation of the
last kernel by $S_\delta(s)$. Thus
$$
 S_\delta(t)\le C/\sqrt t+
 C(1+B)\int_0^t (t-s)^{-1/2}S_\delta(s)ds .
$$
Taking the supremum of $\sqrt t S_\delta(t)$ up to $h$, finite
for fixed $\delta$, absorbs the second term by the beta integral
$\pi$. Sending $\delta$ to zero gives the asserted density bound
by weak convergence. In particular with drift $O(1/\tau)$ on an
interval of length $\tau$, apply this only on the last $c'\tau^2$
units to get the bound $C/\tau$.

## Removing the endpoint cutoff width

Use the smooth approximations and notation of
[the short transition argument](PRICE_TAIL_H.md) started at zero,
with fixed distance $d>0$ and small duration $\tau$.
For any smooth increasing cutoff $f$ rising from zero at $d$ to one
at $d+\epsilon$, $0<\epsilon<d$, we have
$$
 (d/2)\Pr(X_\tau\ge d+\epsilon)\le E[f'(X_\tau)Z_\tau],
 \qquad
 Z_\tau=\int_0^\tau \sigma_s^2 e^{L_s}ds ,
$$
where $L_s=\int_s^\tau(b_x-\sigma_x^2/2)du+\int_s^\tau\sigma_x dW$
along the solution. Put $p=1/\tau\ge2$. For any constant $K>0$,
$e^{L_s}\le e^K+e^{-(p-1)K}e^{pL_s}$.
The stochastic exponential with integrand $p\sigma_x1_{[s,\tau]}$
defines a probability law by boundedness for fixed $\tau$. The
remaining deterministic upper factor in $e^{pL_s}$ is at most
$e^{C/\tau}$ by the uniform spatial derivative bounds. Under this
tilt the drift is bounded by $C/\tau$ and the variance is unchanged.
The endpoint estimate therefore gives
$$
 E[f'(X_\tau)e^{pL_s}]\le e^{C/\tau} C/\tau
$$
uniformly in $s,\epsilon$, since $\int f'=1$. Integration in $s$
gives an upper bound for the original right side of
$C e^K\tau E[f'(X_\tau)]+C\exp((C-K/2)/\tau)$.
Choose $K$ so the last term is absorbed by half the left side,
using the Brownian lower bound at distance $2d$ from the short
transition argument. Thus
$$
 \Pr(X_\tau\ge d+\epsilon)\le C_d\tau E[f'(X_\tau)] .
$$
The constants are independent of spatial mollification. Pass to
the Lipschitz coefficients at fixed smooth cutoff by stability
and the absence of terminal atoms.

As in the hitting-time argument, start now at the original point
and stop at outward level $l-d$ with $d=a_*/2$. Take the same
cutoff translated to start at $l$ and use the bound for the
remaining time $\tau\le t$. With $U_t=e(X_t-x_0)$,
$$
 Q_t(l+\epsilon)\le C_dt\,E[f'(U_t-l+d)] .
$$
The contribution without a hit vanishes. Choose $f'$ an approximate
identity from the right at $d$ and send $\epsilon$ to zero at
Lebesgue points. This proves the claimed price bound. In particular
$Q_t(l+h)\le e^{-h/(C_dt)}Q_t(l)$ by integration.

## Linear excess and exact sampling at the threshold

Use $Z=U_t-l$, $C=E[Z_+]$, $N=E_r[Z_+V]/C$ and
$P=a(t,x_l)q(t,x_l)/2$ with $x_l=x_0+el$.
The tail bound implies $C\le C_1tQ_t(l)$ and $Q_t(l)\le C_2tP$.
Consequently $P/C\ge c/t^2$. The strike derivative is no longer
averaged in the following time identities:
$$
 C'=P+O(Q_t(l)),\qquad (CN)'=P(n+D)(t,l)+O(Q_t(l)),
 \qquad D=E_r[V^2\mid X]/n-n .
$$
Indeed smooth the positive part in price and use the generator on
the payoff and its product with $V$. The second price derivative
converges to a unit mass at $x_l$. The density and conditional
moments are continuous in price on positive strips by the retained
regularity and the coefficient $a$ is Lipschitz in price.
The first derivative and undifferentiated terms cost $O(Q_t(l)+C)$
by boundedness. Pass on compact positive time strips before
decreasing time to zero. Thus
$$
 N'=(P/C)(D+n-N+O(t)).
$$
The normalized linear excess weight concentrates within $O(t)$
of the threshold by the same geometric interval argument as for
the squared excess (replace squares by first powers).
If $\sup_{0\le h\le kt}(n(t,l+h)-n(t,l))_+\to0$ for every fixed
$k$, then $(N-n)_+\to0$. No continuity of $D$ at time zero is
needed. Since $(\log C)'=(P/C)(1+O(t))$, the Brownian lower
bound on $C(s)$ gives $\int_s^{2s}P/C\le C_3(1+l)^2/s$ just as
for squared excess. Integrating the last ratio identity yields
$$
 \fint_s^{2s}D(t,l)dt\le C_4 s+
 C_4(1+l)^2\left(s+\sup_{s\le t\le2s}(N-n)_+\right)\to0 .
$$
In particular this holds automatically at thresholds on rays
where the conditional mean is nonincreasing outwards at small times.

## One possible spatial upgrade

Suppose the one-sided mean test holds at almost every threshold
on each ray. For each fixed $a_*>0$ use the finite measure
$d\mu=(1+l)^{-2}dl$ on $l\ge a_*$. Then the slab average of
$\int D\,d\mu$ tends to zero by dominated convergence. Suppose
also that for every $d>0$ there is $c_d>0$ such that at small
times on either ray
$$
 \sup_{l\ge a_*} D(t,l)>2d
 \quad\Longrightarrow\quad
 \mu\{l\ge a_*:D(t,l)>d\}\ge c_d .
$$
This rules out increasingly narrow or escaping peaks but does
not require a spatial modulus of $D$. Markov's inequality now
gives vanishing slab averages of the supremum. The
[averaged variance argument](AVERAGED_VARIANCE.md) identifies
one-time laws and then path laws under the retained hypotheses.
Neither the one-sided mean test nor the peak condition nor the
remaining score and regularity assumptions follow here from HLC.
