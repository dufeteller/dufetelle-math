# A quantitative reciprocal-tail test for general (H)

[Peak width](PEAK_WIDTH.md) gives a fixed square-integral test and explains the critical concentration scale.

## Statement

Use the single calibrated law of [hazard transfer](HAZARD_TRANSFER.md):
bounded real-factor coefficients, a uniformly positive bounded smooth
multiplier with bounded first time and first and second spatial
derivatives, and arbitrary (H). Write $x$ for outward price displacement
in either direction $e=\pm1$, $n=E[V\mid x]$, $w=E[V^2\mid x]/n$,
$D=w-n$. For each $a_*>0$, all $R\ge 1+a_*$ and small $s$,
$$
 \int_s^{2s}\int_{a_*}^R D(t,x)\,dx\,dt
 \le C_{a_*} R^5 s^2 .
$$
No spatial regularity of the conditional moments or joint score test
is used for this estimate. In particular at fixed $R$ the slab
average of the length where $D>d$ is $O_R(s/d)$.

## Scalar entropy on an expanding interval

Use $\theta=t/s$, $Q=\Pr(X_t>x)$ in outward coordinates, $q=-Q_x$,
$r=sq/Q$, $a=a(s\theta,x_0+ex)$ and $b=a_x+ea$. Then
$$
 2s(\log Q)_\theta=a r^2-s a r_x-s b r,\qquad
 2r_\theta=\partial_x(s a r_x+s b r-a r^2).
$$
All space-time estimates below are in scaled time, say
$1/2<\theta<3$ and $-4<x<R+5$, shrinking the rectangle by
fixed margins when needed. The local regularity justification of
[hazard transfer](HAZARD_TRANSFER.md) applies for each fixed $R,s$.
The time-changed Brownian lower bound gives $-s\log Q\le C R^2$
on this rectangle, and hence $\int r\,dx\le C R^2$ at each time.
Integrating the first equation against a spatial cutoff with bounded
derivative gives $\iint r^2\le C R^3$: integrate $a r_x$ by parts
and use the endpoint bound on $s\log Q$ over length $O(R)$.

Test the second equation with $\chi^2\log(1+r)$ and a time cutoff
supported inside the slab and equal to one on $[1,2]$. Here $\chi$
rises from zero to one on a fixed negative interval, stays one
through $[0,R+2]$, then decreases to zero on a unit interval.
The time cost is $O(R^3)$ since the entropy primitive is bounded
by $r^2$. The transport contribution after one more integration
by parts is
$$
 \int (\chi^2)' a [r^2\log(1+r)-P(r)]-\int \chi^2 a_x P(r),
 \qquad P(r)=\int_0^r z^2/(1+z)\,dz .
$$
The bracket is nonnegative by differentiation and $P(r)\le r^2/2$.
The right cutoff therefore costs nothing. At the left cutoff $Q$
is bounded below by a fixed constant for small $s$, and the scalar
smoothing estimate gives $q\le C/\sqrt s$, so $r$ is bounded.
Young absorbs the diffusion cutoff term and the term with
$s b r r_x/(1+r)$, since $(1+r)\log^2(1+r)\le C(1+r^2)$
and $r^2/(1+r)\le r$. The remaining cutoff cost is bounded
by $Cs\int(1+r^2)$. This yields
$$
 s\int_1^2\int_0^{R+2} r_x^2/(1+r)\le C R^3 .
$$
The test can be justified by time mollification on interior strips,
as for the bounded entropy test, since $r$ is locally bounded for
each fixed $s,R$.

Put $u=1+r$. At each time on $[0,R+2]$,
$\sup u\le C R^2+\int|r_x|\le C R^2+C R(\int r_x^2/u)^{1/2}$.
Thus $\int u^3\le(\sup u)^2\int u$ gives
$\iint u^3\le C R^7/s$. In particular
$$
 s\iint r|r_x|
 \le s\left(\iint r_x^2/u\right)^{1/2}
       \left(\iint u^3\right)^{1/2}\le C R^5 .
$$

## Testing the unnormalized first moment

Let $G$ denote the conditional covariation rate of oriented price and
$V$, and $f$ twice the conditional drift of $V$. Both are bounded.
As in [first moment balance](WING_BALANCE.md),
$$
 2(qn)_t=(aqw)_{xx}+e(aqw)_x-2(qG)_x+qf .
$$
Choose $0\le\psi\le1$ equal to one on $[a_*,R]$, supported in
$(0,R+2)$ with first two derivatives bounded independently of $R$.
Test by $\psi/Q$. Its spatial derivatives through order two and
its time derivative are locally square integrable for fixed $s,R$
since $Q$ is locally bounded below and $q_x,Q_t$ are locally
square integrable. Smooth approximation is legitimate against
the locally bounded flux densities. In scaled time this gives
$$
\begin{aligned}
 2\partial_\theta\int\psi rn
 ={}&\int\psi\left[a r^3 D+s a r(w+n)r_x+
                   s(bn-eaw)r^2\right]\\
 &+\int a w r[s^2(\psi''-e\psi')+2s\psi' r]\\
 &+\int 2G r(s^2\psi'+s\psi r)+s^2\int f r\psi .
\end{aligned}
$$
In particular the time derivative of $1/Q$ produces the negative
$n$ term in $D$, without differentiating any conditional moment.
Integrate on $[1,2]$, using a.e. endpoints or the absolutely continuous
representative of the tested integral. Endpoints cost $O(R^2)$.
The mixed derivative estimate above and the first two moment bounds
on $r$ therefore give $\iint\psi a r^3 D\le C_{a_*}s R^5$.
On $x\ge a_*$ the [tail-to-density bound](LINEAR_EXCESS.md)
gives $r\ge c_{a_*}>0$. Ellipticity, $D\ge0$ and $dt=s\,d\theta$
give the claimed estimate.

## Conditional path consequence

For the additional solution hypotheses of
[averaged variance](AVERAGED_VARIANCE.md) replace the variance test
as follows. Suppose on each ray the oscillation of $D(t,\cdot)$
over pairs with
$|(1+x)^{-k}-(1+y)^{-k}|\le t^\nu$
tends uniformly to zero, with $k>4$ and $0<\nu<1$.
Indeed summing the estimate on dyadic annuli gives
$\int_s^{2s}\int_{a_*}^\infty D (1+x)^{-k-1}dxdt\le C s^2$
since $\sum_{j\ge0}2^{(4-k)j}<\infty$.
A supremum above $2d$ forces $D>d$ on coordinate length at least
$s^\nu$ for sufficiently small $s$, also near either endpoint.
The fraction of such times is at most $C_d s^{1-\nu}$.
Thus the time-averaged supremum vanishes and the previous comparison
gives equality at each date and then on path space. The shrinking
coordinate scale allows deterioration of the spatial modulus as
time tends to zero. This condition, the reference score and solution
regularity remain additional, and unbounded multipliers are not
covered here. Lean checks the scalar expansion and selected
inequalities, not the analytic theorem.
