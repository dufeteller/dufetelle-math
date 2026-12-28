# An exponential occupation bound from harmonic excess

## Result for one calibrated law

Use the single-law bounded smooth-multiplier setting of
[reciprocal tail](RECIPROCAL_TAIL.md), with (H). Assume the
positive-strip regularity needed for the moment equations and
locally bounded price and moment densities on positive strips.
We use no small-time derivative or increment bounds for the mean,
no reference score test and no inequality comparing two laws.

Use either outward coordinate $X=e(X_{\rm price}-x_0)$,
$e=\pm1$, and denote its variance target by $a$. Set
$n=E[V\mid X]$, $D=\operatorname{Var}(V\mid X)/n$, $q$ the
price density and
$$
 \phi(v)=1_{\{v>0\}}(\exp(ev)-1)/e,\quad
 C(t,z)=E\phi(X_t-z),\quad B(t,z)=E[\phi(X_t-z)V_t].
$$
Write $p=-C_z/C$, $k=aq/(2C)$, $N=B/C$.
Fix a lower threshold $l>0$, start at price threshold $z>l$
and date $t$ small, and run time backwards with $v=t-r$.
The auxiliary threshold diffusion under the weighted measure is
$$
 dZ_r=a(v,Z_r)(e/2-p(v,Z_r))\,dr+\sqrt{a(v,Z_r)}\,dW_r,
 \qquad Z_0=z .
$$
Stop on reaching $l$ or the earlier date $t_0\in(0,t)$,
whichever comes first, and denote the elapsed stopping time by
$\sigma$. There are constants $\lambda,c,K>0$ independent of
$z,t_0,t$ such that
$$
 E^*\exp\left(\lambda\int_0^\sigma kD(v,Z_r)\,dr\right)
 \le K\exp(c(z-l)).
 \tag{1}
$$
In particular
$$
 E^*\int_0^\sigma \frac{D(v,Z_r)}{v^2}\,dr
 \le K_l(1+z-l).
 \tag{2}
$$
Here and below $kD(v,Z_r)$ denotes the product evaluated at
the displayed space-time point. This auxiliary motion is a
diffusion of thresholds, not a time reversal of the joint model.

## Cancellation and construction

The payoff satisfies $\phi''-e\phi'=\delta_0$. With
$\mathcal L=a(\partial_{zz}+e\partial_z)/2$ the two exact
equations are
$$
 C_t=\mathcal L C=aq/2,\qquad
 B_t-\mathcal L B=aqD/2+J,
 \quad J=E[\phi'(X-z)G+\phi(X-z)f/2] .
$$
Indeed $C_{zz}+eC_z=q$ and $B_{zz}+eB_z=qn$.
Here $G$ is the conditional covariation rate of outward price
and multiplier, and $f$ twice the conditional drift of the
multiplier. The equations follow by smoothing the kink in the
[first moment balance](WING_BALANCE.md), then removing the
cutoff using bounded characteristics and exponential price moments.
Thus $|J|/C\le K_0(1+p)$ since $E\phi'=-C_z$.
No derivative of $n$ occurs.

Start the unweighted threshold process with drift $ea/2$ and
variance $a$ at reverse date $v$. The stopped process
$C(v,Z_r)/C(t,z)$ is a true martingale. It is locally a martingale
by the first equation and bounded on the stopped domain by the
uniform exponential price moment divided by the fixed positive
denominator. Positivity on positive strips follows from scalar
ellipticity. The density change by this martingale gives exactly
the stated drift by Girsanov. This constructs a nonexplosive
stopped process without a global bound on $p$. All calculations
can first be stopped also at an upper threshold. For time-measurable
coefficients the displayed equations give locally bounded weak
time and second spatial derivatives on positive strips. The
localized Itô formula follows by space-time smoothing and the
scalar density estimate on interior time intervals (or the
parabolic Sobolev Itô formula), then localization under the
equivalent measure.

Under this measure the drift of $N(v,Z_r)$ is exactly
$-kD-J/C$. This follows by the quotient rule, since the drift
correction $a C_z/C$ cancels the quotient cross term.
Write $m\le N\le M$ with $m>0$ from the multiplier bounds.

## Exponential bound

Let $A_r=\int_0^{r\wedge\sigma}kD\,du$ and
$P_r=\int_0^{r\wedge\sigma}(1+p)\,du$, using the running
space-time point. For $\alpha=1/M$ and $\beta=K_0/m$,
$$
 \exp(\alpha A_r-\beta P_r)N(t-(r\wedge\sigma),Z_{r\wedge\sigma})
$$
is a nonnegative local supermartingale. Indeed its drift divided
by the exponential is at most
$(\alpha N-1)kD+(K_0-\beta N)(1+p)\le0$.
Consequently $E^*\exp(\alpha A_\sigma-\beta P_\sigma)\le M/m$.

For $a\ge a_0>0$ the stopped threshold equation gives
$$
 a_0\int_0^\sigma p\,dr
 \le z-l+\|a\|_\infty t/2+\int_0^\sigma\sqrt a\,dW .
$$
The martingale on the right has quadratic variation bounded by
$\|a\|_\infty t$. Its exponential moment estimate controls
$E^*\exp(\beta P_\sigma)$ by $K\exp(K(z-l))$. Multiplying
the two bounds by Cauchy-Schwarz proves (1) with
$\lambda=\alpha/2$. When $G=0$, the cost $K_0(1+p)$ can be
replaced by a constant and the exponential bound is uniform
in the starting threshold.

Finally [Mills under (H)](LINEAR_EXCESS.md) gives
$Q(v,z+h)\le Q(v,z)\exp(-c_l h/v)$ and $Q(v,z)\le C_l v q(v,z)$.
Integrating the tail against $\phi'$ yields $C\le C_l v^2 q$,
so $k\ge c_l/v^2$. Jensen yields (2).

## What this controls

For a fixed height $d>0$ the probability of spending at least
$\epsilon t$ units above that height before stopping is at most
$$
 K\exp\left(c(z-l)-c_l d\epsilon/t\right).
$$
This holds for moving superlevel sets and does not require
spatial widths. In particular it vanishes for fixed $\epsilon,d$
and $z-l=o(1/t)$. It is a bound along the weighted threshold
diffusion. It does not bound the time spent by the spatial
supremum above $d$. A separate transfer argument is required
before using [averaged variance](AVERAGED_VARIANCE.md).
The result is analytical and is not a Lean certification.

[Two-law flux stability](PAIR_FLUX_OCCUPATION.md) applies the common threshold process to differences of calibration corrections.
