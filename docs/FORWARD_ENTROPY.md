# Automatic forward similarity by a weighted flux entropy

[Scalar regularity and central dilations](FORWARD_SCALAR_ENERGY.md) replaces the joint derivative by a condition on the mean alone.

## Theorem

Use the [forward frozen problem](FORWARD_CENTER.md) on $0<t<T$
with arbitrary initial probability $\mu$ of the factor and fixed
Borel $0<a\le v(y)\le b<\infty$. No restriction on $b/a$ or on
the number or separation of levels is imposed. Assume the joint
flux per unit price has a density with respect to $\mu$ whose weak
price derivative belongs to $L^2_{\rm loc}(dt\,dx;L^2(\mu))$
on positive time. Then every such distributional solution equals
the forward similarity profile. Neither the mean nor the law is
assumed similar. The regularity assumption is extra. It is not
deduced here from the general existence hypotheses.

Put $\tau=\log t$, $z=x/\sqrt t$. Write $p,H$ for the rescaled
densities relative to $dz\,d\mu$, multiplying the original densities
by $\sqrt t$. Put $q=e^{-z^2/4}/\sqrt{4\pi}$, $S=\int vp\,d\mu=Mq$.
Use $P,K,M_*$ for the stationary profiles of the center theorem.
We have
$$
 p_\tau=\partial_z j,\quad j=H_z+zp/2,\quad H=vp/M,
 \quad \int j\,d\mu=0,\qquad K_z/K=-z M_*/(2v).
$$
All factor integrals below use $\mu$. The stationary center density
$1/J_C(v)$ is bounded above and below by positive constants from
the finite level bounds. Thus $|\log K|\le C(1+z^2)$ and $K$ is
bounded above and bounded away from zero on compact price intervals.

## Cancellation

Define
$$
 E=\int vp\log(H/K)\,dz\,d\mu,\qquad
 D=\int v j^2/H\,dz\,d\mu .
$$
Use zero for $0\log0$ and $0^2/0$. The energy density in price
is $S$ times the relative entropy of $H/q$ with respect to $K/q$
and is nonnegative. It is a convex perspective in $p$, with
derivative $v\log(H/K)$, because normalization uses $S=\int vp$.
The key point is
$$
 \partial_z\log(H/K)=j/H+z(M_*-M)/(2v).
$$
Pairing with $v j$ eliminates the entire second term by $\int j=0$.
This uses calibration rather than a bound on the contrast.

## Integrability and the weak energy inequality

First, on every unit interval of log time contained in the domain,
$$
 \int_{\tau_0}^{\tau_0+1}\int (p^2+H^2)\,dz\,d\mu\,d\tau\le C(a,b).
$$
Indeed dilate in original time to $[1,e]$. Disintegrating over $\mu$
gives probability curves in price for almost every factor, satisfying
the scalar forward equation with variance coefficient $v/M$ in
$[a/b,b/a]$. Countable testing suffices. Apply the spatial mollification
and resolvent estimate at the end of the center proof to each curve:
the nonnegative product dominates $(a/b)u_\epsilon^2$ globally,
and the kernel bound makes the integrated estimate independent of
the curve and starting time. Pass to densities and integrate over
$\mu$. Scaling back changes the estimate only by fixed constants.
In particular the entropy has uniformly bounded integrals on unit
log intervals, by the Gaussian price marginal and $x\log_+x\le x^2$.

For a compact spatial cutoff $\chi\ge0$, let $h=H/q$, $k=K/q$.
Use the regularized functional with density
$$
 S\int (h+\delta k)\log(h/k+\delta)\,d\mu .
$$
It is convex by the perspective formula. Put
$B=\log(h/k+\delta)$, $A=\int k B\,d\mu$. The derivative in $p$
is $v(B+\delta A)$: in differentiating $h=vp/S$ the scalar
terms from the derivative of the logarithm cancel.
For fixed $\delta>0$ the derivative times $\chi$ is locally
$L^2_\tau H^1_z(L^2(\mu))$ by the assumed regularity of $H$ and
the local bounds on $K,K_z/K$. The time derivative of $p$ lies
in the corresponding dual spatial space by the flux equation.
For clarity, convexity bounds the backward difference quotient
of the functional above by pairing the derivative at the later
time with the backward difference quotient of $p$. Integrate between
two Lebesgue times, then pass to the limit by strong convergence
of time averages of $j$ in local $L^2$. This gives the upper energy
inequality with right side $-\int j\partial_z[\chi v(B+\delta A)]$.
This step needs no time derivative of the multiplier-weighted mean.

Now
$$
 B_z=\frac{j+z(M_*-M)H/(2v)}{H+\delta K}.
$$
The second part paired with $v j$ tends locally in integral to zero
by domination and the cancellation above, since $j=0$ a.e. on
$H=0$ by the Sobolev level-set property. The $\delta A_z$ term
vanishes in local $L^2$: $\delta B_z$ tends to zero by the same
property and is dominated locally by $C(|j|+H)$, while $\delta B$
tends to zero in local $L^2$ by the log bound. Endpoint energies
converge by dominated convergence at almost all times.

Take $\chi=\psi_R^2$ with $\psi_R$ equal to one on $[-R,R]$,
zero outside $[-2R,2R]$, and $|\psi_R'|\le C/R$. Absorb the
cutoff derivative term involving $B$ against half the regularized
dissipation. Its remaining cost is bounded by
$$
 C R^{-2}\int_{R<|z|<2R} v(H+\delta K)B^2
$$
integrated also in time and factor. First send $\delta$ to zero
for fixed $R$. The limit integrand is integrable globally on finite
time strips: $H\log^2(H/K)\le C[H^2+\sqrt H+(1+z^4)H]$ and
$\int\sqrt H\,d\mu\le\sqrt q$. Thus the remaining cost vanishes
as $R$ grows. Fatou on the nonnegative dissipation gives
$$
 E(\tau_2)+\tfrac12\int_{\tau_1}^{\tau_2}D(\tau)d\tau
 \le E(\tau_1)
$$
at common Lebesgue endpoints (use countable regularizations and
cutoffs). The unit-interval bound shows that the nonincreasing
representative of $E$ stays bounded toward $-\infty$.
Consequently $D$ is integrable on every past half-line.

## Identifying the zero-dissipation limit

Choose times $\tau_n\to-\infty$ with $D_n\to0$ and
$\int(p_n^2+H_n^2)\le C'$ by the unit-interval bounds and Markov.
We use ordinary slices with the spatial Sobolev property and the
correct marginals. Define
$$
 r_n(z)=\int_0^z u M_n(u)/2\,du,\qquad
 a z^2/4\le r_n(z)\le b z^2/4 .
$$
Pass to a locally uniform limit $r$ by the uniform local Lipschitz
bounds. On $[-R,R]$,
$$
 \partial_z(e^{r_n/v} H_n)= e^{r_n/v} j_n,\qquad
 \int |j_n|\le \sqrt{D_n/a}.
$$
Let $c_n(y)$ be the average of $e^{r_n/v}H_n$ on $[-1,1]$.
Its $L^1(\mu)$ norm is bounded independently of $n$. The one-dimensional
fundamental theorem gives
$\|H_n-e^{-r_n/v}c_n\|_{L^1([-R,R]\times\mu)}\to0$ for every $R$.
The same is true on the line by Gaussian tails of both terms.

The factor marginal now prevents any loss through oscillation in
the factor variable. Put
$$
 B_n(v)=\int_{\mathbb R}(M_n(z)/v)e^{-r_n(z)/v}dz .
$$
These functions are bounded above and below by positive constants
and equi-Lipschitz on $[a,b]$ by the Gaussian bounds. Extract a
uniform limit $B_\infty$. Since $\int p_n dz=1$ for $\mu$-a.e.
factor and $p_n=M_n H_n/v$, we have
$\|1-c_n B_n(v)\|_{L^1(\mu)}\to0$. Thus $c_n\to1/B_\infty(v)$
strongly in $L^1(\mu)$. This proves strong global $L^1$ convergence
of $H_n$ to a flux $H_\infty$.
The formula $M_n=q/(\int H_n/v\,d\mu)$ then gives a.e. convergence
along a subsequence and $p_n\to p_\infty$ in $L^1$. Passing to
$j_n\to0$ in distributions proves stationarity. Both marginals
pass to the limit, so the center uniqueness theorem gives
$H_\infty=K$ and $p_\infty=P$.

Finally $E_n\to0$. On compact price intervals this follows by
uniform integrability of $H_n\log(H_n/K)$ from the slice $L^2$
bound. On the tails use $H_n|\log H_n|\le
C(\sqrt{H_n}+H_n^{3/2})$, Cauchy-Schwarz for the second term with
the uniform $L^2$ bound and Gaussian tail mass, and the bound on
$\log K$. Since $M_n$ is bounded, these estimates apply to the
energy. Monotonicity and nonnegativity force $E=0$ everywhere in
the a.e. sense. Hence $H=K$, and normalization recovers $p=P$.

This proves automatic similarity for the stated spatial energy
class only. It does not show that arbitrary initial blow-ups of
the original equation have that regularity, or identify the full
nonlinear LSV trajectory law. The Lean additions cover algebra
and the integrated cancellation, not the weak chain rule.
