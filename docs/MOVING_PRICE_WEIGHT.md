# A moving price-dependent factor scale

This extends [critical-weight comparison](CRITICAL_WEIGHT.md) with
$V=Y$ on the entire price line. It removes the implied global upper
bound on the conditional mean. It is still conditional on a uniform
shape condition for one solution and on regularity of a comparison
scale. There is no assertion that these follow from HLC.

The [perturbed power argument](MOVING_CORRELATION.md) allows small nonzero covariance under additional reference moment and scale bounds.

## Theorem

Use zero covariance, target (H), a price atom and the same autonomous
positive factor assumptions and unconditional moment bounds as in
the critical-weight note. In particular $d=g(t)y$, $2m-g\ge c>0$,
$b=m+b_1$, $|b_1|\le C y$, $b_1$ uniformly Lipschitz in $y$, and
$\sup_t E(Y_t^{-p}+Y_t^2)<\infty$ for some $p>1$.
Assume $V=Y$ up to common positive time-price scaling.

Let $B(t,x)>0$ be a locally Lipschitz function up to time zero, with
$|\partial_x\log B|+|\partial_t\log B|\le K$ almost everywhere.
No uniform bound on $B$ or $1/B$ is imposed. At each section use
$v=y/B(t,x)$. For the **second law only**, denote the conditional law
of $v$ given price by $P_2$ and let $C$ be its CDF after weighting by
$\max(1,v)$ and normalizing to mass one. Suppose that for some
$\delta>0$ almost everywhere under $q\,dt\,dx$,
$$
 \int_0^1 C(v)^2\frac{dv}{v}
 +\int_1^\infty(1-C(v))^2\frac{dv}{v}\le1-\delta .
$$
Then the two solutions have the same continuous path law.

For instance the [signed criterion](SIGNED_TAIL.md) gives a sufficient
test $P_2((0,v])\le n v$ below one and $3E_{P_2}v^2\le8n$,
where $n=E_{P_2}v$. In using this test the gap there is uniform when
$n$ stays bounded below. This includes the residual-mean class of
that note when $1\le n\le4/3$. Thus a scale such as $\sqrt{1+x^2}$
is permitted in the criterion. This does not construct an LSV solution
with that particular scale.

## The price flux on the lower side

Write $P_1$ for the competing section, $m_1=E_{P_1}v$, $S=n-m_1$,
$d_0$ for the CDF difference and $e_0$ for the difference after
tilting each by $v$ and normalizing. All subsequent level calculations
are pointwise in time and price. Put
$$
 W(v)=\max(1,v^{-2}),\quad
 P_*=\int_0^\infty W d_0 e_0\,dv,\quad
 N=\int_0^1 v^{-2} e_0^2\,dv .
$$
We claim $N\le C_\delta P_*$. This estimate is needed only below the
moving cut.

Use the endpoint variables $j,r,g,h,k$ of the signed note, with
$a_*=E_{P_2}(1-v)_+/n$, $X=\int(j'^2+r'^2)$ and
$D_*=\int((h-g)^2+k^2)$. In this paragraph $g$ denotes the log-profile,
not the factor variance coefficient. The exact trace square gives
$$
 D_*+2a_*^2\le(1-\delta)(1+a_*)^2,\qquad
 m_1P_*\ge c_\delta(X+S^2).
$$
Indeed $0\le a_*\le1+\sqrt2$ by the first inequality, so both $D_*$
and $a_*$ are uniformly bounded. Absorb the mixed product as in the
signed note, retaining a uniform fraction of $X$ and $\delta S^2/8$.
All identities hold section by section because inverse and positive
moments are finite there. No uniform conditional moment assumption
is needed for integration by parts in the log variable. Since
$n(1+a_*)=E_{P_2}\max(1,v)\ge1$, we have $n\ge h_0=1/(2+\sqrt2)$.

If $m_1\ge h_0/2$, the lower flux identity with $x'=-\log v$ reads
$m_1 e_0(v)/v=-j'(x')+Sg(x')$.
Moreover $\int g^2\le\int(h+g)^2\le(1+a_*)^2$ by the signed
criterion. Since $dv=e^{-x'}\,dx'$ after reversing the limits,
$m_1^2 N\le C(X+S^2)$, proving the claim in this case.

If $m_1<h_0/2$, use $S\ge h_0/2$. For any probability of mean $m'$
on positive levels the tilted CDF $G$ satisfies
$\int_0^1 G(v)v^{-2}dv=E(1-v)_+/m'\le1/m'$ by Tonelli.
The squared difference of two CDFs is at most their sum. Hence
$m_1N\le1+m_1/n\le2\le 8S^2/h_0^2$. This proves the claim without
a lower bound on the competing mean.

## Energy with a moving interface

Use $F,J,U$ in **physical factor coordinates** as in the critical-weight
note. Thus $F=q d_0(y/B)$, $J=a q e_0(y/B)$ and
$2U_t=\partial_xJ+\partial_y(gyU_y)-2bU_y$.
Take $w(t,x,y)=W(y/B)$ and $Z=\sqrt w U$. The price pairing at
fixed $(t,x)$ is
$$
 P=\int wFJ\,dy=a q^2 B P_*\ge0,\qquad
 \int_{y<B}wJ^2\,dy=a^2 q^2 B N\le C P .
$$
The weak derivatives of $w$ in price and time equal
$2 w 1_{y<B}$ times the corresponding log derivatives of $B$.
There is no interface measure because the two formulas for $w$ agree.
Testing by $e^x w U$ gives the price term
$-e^x[P+\int w_x UJ\,dy]$ since $U_x+U=F$.
The derivative error in brackets is bounded in absolute value by
$C\|Z\|_{L^2_y}\sqrt P\le P/2+C'\|Z\|_{L^2_y}^2$.
The time derivative of the weight costs at most $2K\|Z\|_{L^2_y}^2$
inside the price integral. No derivative of the unknown conditional
mean appears.

The factor calculation is unchanged with $Z=BU/y$ below $B$ and
$Z=U$ above it. At fixed time and price $B$ is a scalar, and both
traces agree. After integrating the drift derivative we retain
$-gyZ_y^2-c1_{y<B} Z^2/y+C Z^2$ as an upper bound in the integral.

## Justifying the price tails

An exponential growth bound on $B$ can be used without restricting
its rate. The identity
$$
 \int_{\mathbb R}e^x F(t,x,y)\,dx=0
$$
is essential for this. Indeed the stochastic exponential $e^{X-X_0}$
is a true martingale on the horizon since its one-time marginals
are those of the scalar bounded-variance target and hence have
expectation one after normalization. Under the corresponding change
of measure the autonomous factor drift is unchanged by zero covariance.
Its scalar law is unique by the Lipschitz drift and the square-root
diffusion modulus (the scalar Yamada-Watanabe criterion). Thus the
two weighted factor marginals agree. This reasoning requires only
the original comparison from the common price atom.

In particular $U=e^{-x}\int_{-\infty}^x e^zF(t,z,y)\,dz$ can also be
written as the negative integral from $x$ to infinity with the same
prefactor. For every $K'>0$ these two formulas give
$$
 \int e^{K'|x|} U^2\,dx
 \le C_{K'}\left(\int e^{(K'+2)|x|}|F|\,dx\right)^2 .
$$
For $x<0$ use the first formula with $z\le x$, and for $x>0$ use the
second with $z\ge x$, bounding $e^{z-x}$ by $e^{|z|}$ on the latter
side. The remaining exponential in $|x|$ is integrable. By Holder,
the target exponential moments and the factor moment bounds, the
right side is $O(y^{2p'})$ near zero for $1<p'<p$ and $O(y^{-d'})$
at infinity for some $d'>1$, uniformly in time. Since
$w\le 1+C e^{2K|x|}/y^2$, the weighted $Z^2$ endpoint bounds of the
critical-weight proof follow. For the absolute price pairing use
$|J|\le C q$ and $\sup_x e^{K'|x|}q(t,x)\le C_{K',T}t^{-1/2}$ from
the same scalar Gaussian bound. Its factor integral is finite by
$p>1$ at zero and the second moment at infinity.

Apply the localized energy identity of the critical-weight proof
first on compact price and factor strips. The locally Lipschitz
weight is allowed by time regularization or the time-dependent
Hilbert energy identity there. Remove the price cutoff first.
Its extra term with $UJ$ tends to zero on each factor strip by
the exponential bounds above. For the derivative of $w$ use the
full lower flux estimate after taking the factor cutoff limit,
not a sign claim on a truncated interval. Indeed $w_x UJ$ is
absolutely integrable by the global $P$ bound and Cauchy-Schwarz.
Factor cutoff errors vanish as before using the weighted $Z^2$
bounds. Gronwall gives equality of the joint laws at every date.
The fixed-denominator path-law step of the critical-weight proof
uses its original weight $y^{-2}$ throughout and needs neither
the moving scale nor the weighted marginal identity at a restart.

## A class of factor transformations

The proof extends to a normalized multiplier $V=W(Y)$ if the positive
level $Z_0^{\rm lev}=W(Y_0)$ and process $Z^{\rm lev}=W(Y)$ are used
as factor data. Here $W$ is a fixed twice continuously differentiable
strictly monotone bijection from the factor interval to $(0,\infty)$.
The original factor is autonomous, with drift $\mu$ and volatility
$\sigma$, and has zero covariance with price. In the new coordinate
$z=W(y)$ assume the coefficients
$$
 b(t,z)=W'(y)\mu(t,y)+W''(y)\sigma(t,y)^2/2,\qquad
 d(t,z)=W'(y)^2\sigma(t,y)^2
$$
are locally bounded and the scalar level equation is unique in law.
Assume $d$ is bounded below away from zero on compact interior strips,
$0<d\le C z(1+z)$, and $b$ is uniformly Lipschitz in $z$ with
bounded value at zero. Require
$$
 d(t,z)/z-2b(t,z)\le -c+Cz,\qquad c>0 .
$$
Use the stated moment and conditional assumptions on the level process,
and take paths in the open interval so ordinary localized Ito applies.

Indeed the critical factor product below the moving cut is now
$-d|\partial_z Z|^2+(d/z-2b)Z^2/z-2bZ\partial_z Z$ with
$Z=\sqrt w U$. The same identity holds everywhere in the linear step.
Thus the required upper bound persists. On a factor transition the
extra cutoff coefficients are bounded by a constant times
$d|\chi'|^2+(d/z+|b|)|\chi\chi'|$. These are $O(1/h)$ near zero and
$O(1)$ on the far transition, so the same limits apply. Local
occupation bounds use finite expected total drift and a true
square-integrable martingale part by the two moments. The change of
measure uses the assumed scalar uniqueness. All price calculations
are in the level coordinate and are unchanged. Path laws pull back
under the continuous inverse of $W$. This extension retains a fixed
ordering of levels, not arbitrary time-price-dependent profiles.

## Remaining hypotheses

The condition still controls the ratio of the reference mean to $B$.
In addition to the lower bound above, the tail argument of the
critical-weight note gives an upper bound on $n$. Thus the theorem
requires a regular scale tracking that mean and a shape constraint
on the rescaled conditional law. The [global mean obstruction](MOMENT_OBSTRUCTION.md)
alone no longer contradicts this criterion. Neither condition has been
deduced from HLC, and the proof uses autonomy and zero covariance.

MovingPriceWeight isolates scalar estimates for the two mean regimes
and absorption. The probabilistic, analytic and trajectory arguments
above are paper proofs.
