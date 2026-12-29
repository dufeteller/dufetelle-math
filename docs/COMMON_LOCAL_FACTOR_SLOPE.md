# A common first-order conditional factor profile without charts

## Result

Use a joint point start $(x_0,y_0)$ on the plane, the full target
(H), bounded factor volatility, and $|b(t,x,y)|\le C(1+|y|)$.
Assume $V,\eta,\rho$ uniformly locally Lipschitz in space and
bounded on compact boxes, $V$ locally uniformly positive, and
$V\le C_J\exp(C_J y^2)$ locally in price. Time dependence can be
measurable. No ordering, chart, or local bounds on $m$ are assumed.

Write $a_0(s)=a(s,x_0)$ and evaluate the other subscript-zero
coefficients at the starting point. Define
$$
 A_t=t^{-1}\int_0^t a_0(s)\,ds,\qquad
 k_t=\frac{\int_0^t\rho_0(s)\eta_0(s)\sqrt{a_0(s)}\,ds}{t A_t}.
$$
For each finite $p\ge1$ there is $C_p$ such that for every sufficiently
small fixed $r>0$, with $J_r=[x_0-r,x_0+r]$,
$$
 \limsup_{t\downarrow0}\frac1{2r}\int_{J_r}
 P(t,x)[|Y-y_0-k_t(x-x_0)|^p]\,dx\le C_p r^{3p/2}. \tag{1}
$$
Use essential limits for sections specified only almost everywhere.
In particular on the same interval and in the same normalized
$L^p$ limit, both means are within $O(r^{3/2})$ of
$V(t,x,y_0+k_t(x-x_0))$, hence of one another. The corresponding
integrated conditional Wasserstein distance has the same order.
The order of limits matters. This does not identify a trace at a
fixed nonzero distance from the initial price.

## 1. Exponentially accurate bracket localization

Write $D_s=a(s,X_s)V(s,X_s,Y_s)/m(s,X_s)$ for the price variance.
Throughout, large constants are chosen independently of $r,t$,
and estimates at fixed $r$ hold for all sufficiently small $t$.
For any prescribed $N$ we claim that outside an event of probability
at most $\exp(-N r^2/t)$ the integrated covariance of the two
martingale parts differs entrywise from
$$
 \int_0^t\begin{pmatrix}a_0&\rho_0\eta_0\sqrt{a_0}\\
 \rho_0\eta_0\sqrt{a_0}&\eta_0^2\end{pmatrix}ds
$$
by at most $C_N rt$, and both integrated drifts are bounded by $C_Nt$.

Indeed Gronwall and the martingale maximal bound give
$\Pr(\sup_{s\le t}|Y_s-y_0|>Lr)\le C\exp(-c L^2 r^2/t)$ for
large fixed $L$ and small $t$. On the unit price neighborhood let
$E_s$ be the set of prices where
$$
 P(s,x)[(1+V)1_{\{|Y-y_0|>Lr\}}]>r .
$$
By the Gaussian factor tail, the growth bound and Cauchy-Schwarz,
$\Pr(X_s\in E_s)\le C r^{-1}\exp(-c' L^2 r^2/s)$.
Since $E_s$ depends on price alone, calibration gives
$$
 \mathbb E\int_0^t1_{E_s}(X_s)(1+D_s)\,ds
 \le C t r^{-1}\exp(-c' L^2 r^2/t).
$$
Markov's inequality at level $rt$ controls this integral except
with probability $C r^{-2}\exp(-c' L^2 r^2/t)$.
On the remaining good price sections and inside the factor tube,
$|m(s,x)-V(s,x,y_0)|\le C_Lr$ by the definition of $E_s$.
Thus $|D_s-a(s,X_s)|\le C_Lr$ there for small $r$.

Stop at the first price displacement $L' r$ with $L'r<1$.
Up to that stop the preceding bounds imply price bracket at most
$(\sup a+1)t$ for small $r$ outside the exceptional events.
The continuous martingale maximal bound with this bracket cap and
the drift $-D_s/2$ bounds the probability of exit on the good event
by $2\exp(-c''(L')^2r^2/t)$. Choose $L,L'$ large enough for $N$,
then shrink $r$. On the resulting event all covariance entries
are within $O_{L,L'}(r)$ of the frozen ones off the bad sections.
On bad sections their absolute values are bounded by $C(1+D_s)$.
This proves the claim without any pointwise estimate on the
conditional density or its inverse.

## 2. A scalar density lower bound at the matching exponent

Uniformly for $|z|\le r$ the calibrated price density satisfies
$$
 t\log q(t,x_0+z)\ge -z^2/(2A_t)-C r^3-o_t(1). \tag{2}
$$
Here and below $o_t(1)$ is uniform in $z$ for fixed $r$.
Use the scalar diffusion of variance $a$ and drift $-a/2$.
Put $u=(1-r)t$, $H=\int_0^u a_0(s)\,ds$. Up to $u$ change
Brownian drift by the deterministic function $z\sqrt{a_0(s)}/H$.
Under this law the scalar path stays within $C r^2$ of
$x_0+z\int_0^\cdot a_0(s)\,ds/H$ with probability tending to one.
Indeed the martingale supremum is at most $r^2$ with probability
tending to one, and the spatial Lipschitz bound gives an integrated
drift error at most $C r$ times the maximum displacement plus $Ct$.
The log inverse likelihood is $-z^2/(2H)$ plus a centered Gaussian
of variance $z^2/H$, so its random part exceeds $-t^{-3/4}$
with probability tending to one uniformly. The Gaussian lower
transition bound over the remaining $rt$ from this tube costs at
most $C r^4/(rt)$ in the exponent apart from a prefactor.
Since $t/H=1/A_t+O(r)$, (2) follows.

## 3. Orthogonal terminal deviation

Set $Z=X_t-x_0$ and $U=Y_t-y_0-k_t Z$. In these coordinates the
frozen integrated covariance is diagonal with entries $tA_t$ and
$t B_t$, $0\le B_t\le B_*$ for a fixed positive $B_*$.
Take $N>2+1/(2\inf a)$ in section 1. Partition $[-r,r]$ into
intervals of length at most $r^2$ with centers $z$.
For a fixed $K$ take $d=K r^{3/2}$ and use the exponential
martingale inequality with direction
$(z/A_t,\pm d/B_*)/t$ in the transformed coordinates.
On the good event, in the chosen cell with $\pm U\ge d$, the
exponential has logarithm at least
$$
 t^{-1}\left(\frac{z^2}{2A_t}+\frac{d^2}{2B_*}-C_N' r^3\right)
 - C_N' r .
$$
Indeed the cell displacement costs $O(r^3)$ before division by $t$,
and the bracket error costs $O_N(r)(r^2+d^2)$ there. The constant
is independent of $K$ once $r$ is small enough that $d\le r$.
The exponential is a nonnegative local martingale of expectation
at most one. Add the exceptional probability from section 1 and
divide by the infimum of $q$ on the cell using (2). The scalar
cost varies there by at most $C r^3$. Choosing $K$ sufficiently
large leaves a strictly positive rate gap of order $r^3$.
Summing the finitely many cells yields
$$
 \int_{J_r}P(t,x)[|U|\ge K r^{3/2}]\,dx\to0
$$
exponentially for fixed small $r$.

Finally (2) and the unconditional Gaussian factor tail bound give
uniform integrated conditional moments of every fixed exponential
square weight on $J_r$ at small times: split at a sufficiently
large fixed factor radius to dominate the scalar cost. Cauchy-Schwarz
therefore removes the exceptional draws even for the stated growth
of $V$. On the other draws use local Lipschitz continuity of $V$.
This proves (1) and the mean estimate by conditional Jensen.
The Wasserstein estimate follows by coupling through the common
point mass at $y_0+k_t(x-x_0)$.

This analytical estimate is local in price and asymptotic in time.
It neither identifies positive-time laws nor proves uniqueness of
trajectory laws. It has not been checked in Lean.

[Moving exponential comparison](QUADRATIC_LOCAL_FACTOR_SLOPE.md) improves the remainder to quadratic order.
