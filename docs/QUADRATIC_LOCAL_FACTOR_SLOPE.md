# Quadratic common conditional profile by a moving exponential test

Under precisely the assumptions of [common local factor slope](COMMON_LOCAL_FACTOR_SLOPE.md)
the exponent $3/2$ there can be replaced by **two**. With the same
notation and any finite $p\ge1$,
$$
 \limsup_{t\downarrow0}\left(\frac1{2r}\int_{J_r}
 P(t,x)[|Y-y_0-k_t(x-x_0)|^p]\,dx\right)^{1/p}\le C_p r^2 .
$$
The conclusions for two means and conditional Wasserstein distances
improve accordingly. We retain the full target (H). Constants below
are uniform for small $r$, with $t$ sufficiently small depending on
$r$. We do not interchange the two limits.

## 1. An auxiliary bounded variance

On the unit price neighborhood replace $V(s,x,y)$ by $v$ obtained
by projecting $y$ onto $[y_0-1,y_0+1]$ in its argument. Write
$n=P[v]$, $D=aV/m$, $D'=av/n$. At each price,
$$
 P[|D-D'|]\le 2a P[|V-v|]/n .
$$
Indeed first change the denominator to $n$ while keeping the numerator
$V$, then change the numerator. The denominator $n$ is uniformly
positive. Integrated over the unit price neighborhood against the
actual price law this error is $O(e^{-c/s})$ by factor Gaussian tails
and the growth assumption. The same holds for the absolute difference
of the square roots by Cauchy-Schwarz, with smaller $c$.
This replacement only estimates integrals under the original law.

For any $y_*$ and any $\mu\ge0$, at each such price,
$$
 P[\cosh(\mu(Y-y_*))|D'-a|]
 \le C P[\cosh(\mu(Y-y_*))|Y-y_*|]. \tag{1}
$$
In fact $|v-n|\le C(|Y-y_*|+P[|Y-y_*|])$ by Lipschitz continuity,
and the two increasing functions of $|Y-y_*|$ have nonnegative
covariance. The bound also holds with the cosh truncated to a
constant after any fixed absolute displacement. This monotonicity
is used only for the test function, with no ordering of $V$.

## 2. A moving test following the price target

Fix a cell center $|z|\le r$ and terminal time $t$. Choose a constant
$\lambda$ and deterministic paths starting at $(x_0,y_0)$ by
$$
 \dot x_s^*=\lambda a(s,x_s^*),\qquad x_t^*=x_0+z,\qquad
 \dot y_s^*=\lambda \rho_0(s)\eta_0(s)\sqrt{a_0(s)} .
$$
Existence follows by continuous dependence on $\lambda$ and
ellipticity, with $|\lambda|\le C r/t$. Both paths move by $O(r)$,
and $y_t^*=y_0+k_t z+O(r^2)$ by spatial Lipschitz continuity of $a$.
Put $H_s=\int_0^s a(u,x_u^*)\,du$, so $\lambda H_t=z$.

Write $\xi=x-x_s^*$, $\zeta=y-y_s^*$, and set
$$
 G_s=\exp(\lambda(x-x_0)-\lambda^2 H_s/2)
     \cosh(\mu_s\xi)\cosh(\mu_s\zeta),\qquad
 \mu_s=(1+L(1-s/t))r^2/t .
$$
Use a smooth cutoff $0\le\chi\le1$ equal to one on the half-unit
box about the start and supported inside the unit box. We claim
$$
 \mathbb E[\chi G_t]\le 2\exp(C_L r^4/t+C_L r). \tag{2}
$$

Here are details of the differential inequality. In the expected
generator of $\chi G$ replace $D$ by $D'$ also in drift and mixed
covariance, using section 1. The error is at most
$C_L t^{-2}\exp(C_L r/t-c/s)$ since on the cutoff support the
test and its first two derivatives are bounded by the first
two factors. The same error covers derivatives of the cutoff
by the Gaussian marginal tails in price and factor and bounded
auxiliary coefficients on this box. The scalar price tail follows
from the calibrated marginal. Absolute continuity in time of
the test suffices by time approximation on this compact support.

Put $u=\tanh(\mu_s\xi)$, $w=\tanh(\mu_s\zeta)$,
$M'=\rho\eta\sqrt{D'}$, $M_0=\rho_0\eta_0\sqrt{a_0}$ and
$a_*=a(s,x_s^*)$. Before cutoff, the auxiliary generator plus
time derivative divided by $G_s$ is
$$
 \tfrac12\lambda^2(D'-a_*)+
 \lambda\mu_s\{u(D'-a_*)+w(M'-M_0)\}
 +\dot\mu_s(\xi u+\zeta w)
 +O(\mu_s^2+|\lambda|+\mu_s).
$$
This follows by differentiating each cosh twice and canceling
the two center velocities. On the box
$$
 |M'-M_0|\le C(|D'-a|+|\xi|+|\zeta|+r),\qquad
 |D'-a_*|\le |D'-a|+C|\xi|.
$$
After multiplication by $\chi G_s$ and expectation, (1) replaces
$|D'-a|$ in upper bounds by $C|\zeta|$, up to exponentially small
errors of the same kind. Explicitly at prices within the half-unit
interval extend the factor cosh by capping it at displacement two,
apply (1), and restore the cutoff. The discrepancy for factors
outside the half-unit interval costs at most $C e^{C_L r/t-c/s}$
by Gaussian tails even with the linear displacement. Prices in
the outer band contribute the same error on the compact support.

Choose $r$ small after fixing $L$ so $\mu_s\le r/t$. The resulting
positive linear displacement term is at most
$C r^2 t^{-2}(|\xi|+|\zeta|)$ in the weighted expectation, with
$C$ independent of $L$. Since $v\tanh(\mu v)\ge |v|-1/\mu$,
choose $L>C+1$ to absorb it with $\dot\mu_s=-Lr^2/t^2$.
The cost of the $1/\mu_s$ error is $O_L(1/t)$, which integrates
to a constant. More precisely this gives a fixed prefactor
$C'_L$ in place of 2 in (2). To obtain (2) as displayed one can
enlarge $C_L$ since $t\le r^4$ in the eventual limit.
The remaining rate is at most $C_L(r^4/t^2+r/t)$, including
$|\lambda|\mu_s r$. The exponentially small additive error is
integrable and tends to zero after shrinking $r$ so $C_Lr<c/2$.
Gronwall starting from one proves the bound.

## 3. Matching lower density cost

For $|x-x_0-z|\le r^3$,
$$
 t\log q(t,x)\ge -t\lambda^2 H_t/2-C r^4-o_t(1). \tag{3}
$$
Run the scalar diffusion to $s_0=(1-r^2)t$ under deterministic
Brownian drift $\lambda\sqrt{a(s,x_s^*)}$. The controlled path
stays within $r^3$ of $x_s^*$ up to $s_0$ with probability tending
to one, uniformly in the cell center. Indeed its drift difference
is bounded by $C+C|\lambda||X_s-x_s^*|$ and its martingale supremum
tends to zero in probability, so Gronwall applies. The inverse
likelihood costs at most $\lambda^2 H_t/2+t^{-3/4}$ in negative
logarithm on a further event of probability tending to one by the
Gaussian variance bound $\lambda^2 H_t=O(r^2/t)$.
The remaining deterministic displacement is $O(r^3)$.
The scalar Gaussian lower kernel over $r^2t$ thus costs at most
$C r^4/t$ apart from the prefactor, giving (3).

## 4. Conditional comparison

On this cell, inside the half-unit box, with $|Y_t-y_t^*|\ge K r^2$,
$$
 G_t\ge \tfrac12\exp(\lambda^2 H_t/2+(K-C)r^4/t)
$$
by $\lambda H_t=z$. Apply (2), divide by the infimum in (3),
and take $K$ larger than the combined constants. The integrated
conditional probability of these draws vanishes exponentially.
The excluded factor tail is negligible even for fixed exponential
square weights by (3) and the unconditional Gaussian tail for
small enough $r$. Cover $J_r$ by finitely many cells of radius
$r^3$ and use the terminal center expansion from section 2.
This proves the assertion and the mean and Wasserstein bounds
as in the linked proof.

This controls a quadratic error after the small-time limit. There
is no claim of equality for fixed price radius, of positive-time
uniqueness, or of Lean verification.

[Positive-time price cells](FINITE_TIME_CONDITIONAL_CELLS.md) gives uniform tail and moment estimates before taking any limit.
