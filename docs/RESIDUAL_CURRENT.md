# An integrated residual current estimate at the price atom

## Scope

Use the coefficients and finite initial law of [price comparison](PRICE_CURRENT.md).
For a single solution assume its positive-strip regularity there also for
each joint subdensity $p_i$ restricted to $Y_0=y_i$, with the same
polynomial log bounds, and for the price marginal $q$. No reference
lower bound or current bound is imposed. Write $\sum$ inside integrals
for summation over the initial labels, $p=\sum p_i$, $m=E[v(Y)|X]$,
$h_i=vp_i/m$, $h=\sum h_i$, $\beta=(aq)_x/q+a$ and
$$
 J_i=(ah_i)_x+ah_i-\beta p_i,\qquad J=\sum J_i.
$$
Then for sufficiently small $T$,
$$
 \int_0^T\!\!\iint J^2/h
 \le \int_0^T\!\!\iint\sum J_i^2/h_i\le C\sqrt T .
$$
In particular $\int_0^T\iint |\beta J|\le C T^{1/4}$, by summing
Cauchy-Schwarz on dyadic intervals using the price estimate below.
This controls the current in its **own** law, integrated in price.
It is not the price-wise two-law condition of the comparison theorem.

## Coordinates and joint trace

Put $a_0=a(t,x_0)$, $A=\int_0^t a_0$, $z=(x-x_0)/\sqrt A$,
$g=\partial_x\log q_0=-z/\sqrt A$, where $q_0$ is Gaussian with
mean $x_0$ and variance $A$. Put $\beta_0=a_0g$.
Use the [frozen center](FORWARD_CENTER.md) at heat time $1/2$
for levels $v_i=v(y_i)$ with the original masses, keeping the labels
separate. Write $c_i(z)$ for each label's flux divided by the standard
normal density, and $N(z)$ for its conditional mean of the multiplier
across labels. Thus
$$
 \sum c_i=1,\quad (\log c_i)'=-z(N/v_i-1),\quad
 |\log c_i|\le C(1+z^2).
$$
Let $G_i$ be the Gaussian density centered at $y_i$ with variance
$\int_0^t d_i$, $d_i=d(t,x_0,y_i)$. Set $K_i=q c_i G_i$,
$\ell_i=\log(h_i/K_i)$ and $E=\iint\sum vp_i\ell_i\ge0$.

There are times tending to zero at which both $E$ and
$\mathrm{KL}(q|q_0)$ tend to zero. To see this, use the compactness
and Fourier argument in the joint trace section of
[price comparison](PRICE_CURRENT.md) **before** its relative log
estimate. No second solution is needed. The limiting labeled law is
the frozen center price subdensity times the centered factor Gaussian
of variance $2\int_0^u D_i$, by substitution and Fourier uniqueness.
The scaled variances of $G_i$ converge uniformly on the clock slab
by weak-star convergence and equicontinuity. Consequently the scaled
$h_i$ differ from $q_0 c_i G_i$ by quantities tending to zero in
space-time $L^1$ there, using convergence in measure of $m$ on compact
sets and tightness. This holds along subsequences of every sequence.

For clarity the log truncation works separately in each label chart.
The conditional Krylov bound in [central Fisher](CENTRAL_FISHER.md)
gives a uniform scaled $L^{3/2}$ bound for each $p_i$, hence also
for $h_i$. Fourth centered moments control the squared negative
log of the scaled Gaussian proxy where it is below one, including
$-\log c_i$. The negative log ratio squared against $h_i$ is bounded
in integral by a constant times the proxy mass. Thus
$\sum\iint h_i|\log(h_i/(q_0 c_i G_i))|$ tends to zero in slab
average by truncation. By the entropy chain rule the same quantity
dominates $\mathrm{KL}(q|q_0)+E/\sup v$, giving the asserted sequence.

## Price control without time continuity of the target

Let $U=\partial_x\log(q/q_0)$ and $R=a_x+a+(a-a_0)g$.
Then $\beta-\beta_0=aU+R$ and $|R|\le C(1+z^2)$.
The two price continuity equations give
$$
 2\partial_t\mathrm{KL}(q|q_0)=-\int qU(aU+R).
$$
Young's inequality and uniform scaled moments imply, from the joint
trace sequence,
$\int_0^T\int q|\beta-\beta_0|^2\le CT$.
In particular $\int_{t/2}^t\int q\beta^2\le C$.

## Entropy production against the moving proxy

All following operations are on positive strips. Spatial cutoffs
are removed using the polynomial assumptions and Gaussian tail
probabilities. The first variation is $v\ell_i$ since the proxy
conditional density $c_iG_i$ is normalized. The common transport
contributes together with its explicit time dependence
$$
 -\iint\sum vp_i (2\partial_t-\beta\partial_x)\log(c_iG_i).
$$
Indeed $2p_{i,t}=\partial_x(J_i+\beta p_i)+
\partial_y((dp_i)_y-2bp_i)$ and $\sum\int h_i\partial_x\log(h_i/q)dy=0$.
Since $(2\partial_t-\beta_0\partial_x)z=0$, the $c_i$ term costs
at most $C t^{-1/2}(\int q|\beta-\beta_0|^2)^{1/2}$ at each time.
Its integral is $O(\sqrt T)$ by dyadic Cauchy-Schwarz.

For the other price term use exactly
$$
 av\ell_{i,x}=vJ_i/h_i+\beta m-a g N+
 v\{(a-a_0)g-(\beta-\beta_0)\}+a g N(1-v/v_i).
$$
The common term $\beta m-a g N$ disappears against $J_i$ after
summation and factor integration. The remaining error has squared
integral against $h_i$ summed over labels bounded by
$C(1+\int q|\beta-\beta_0|^2)$ since
$|v-v_i|\le C|y-y_i|$ and the scaled displacements have bounded
fourth moments. Thus $-\iint\sum v\ell_{i,x}J_i$ leaves a negative
multiple of the asserted current dissipation up to this error.

For each label suppress its index and write $u=G_y/G$, $L=\ell_y$,
$B=d_y-2b$, retaining $d_i$ for the frozen variance rate.
Use $2G_t=d_i G_{yy}$. Integrate the term with $G_{yy}$ once
and the term $-dv'\ell p_y$ once, with $p$ here denoting the
label density. The combined factor contribution to $2E'$ is
$$
 \iint p\left[
 -dvL^2+vL((d_i-d)u-B)+dv'L+
 ((dv')'-Bv')\ell+d_i v'u\right].
$$
The square of $(d_i-d)u$ has uniformly bounded integral against
$p$ by spatial Lipschitz continuity and scaled fourth moments.
Also $\iint p|u|\le C/\sqrt t$ and
$\sum\iint p_i|\ell_i|\le C(1+E)$ by bounding the negative
part against $K_i$. Absorption leaves an upper bound
$C(1+E+t^{-1/2})$.

Integrate from the joint trace sequence and apply Gronwall to obtain
$E(T)+c\int_0^T\iint\sum J_i^2/h_i\le C\sqrt T$.
The unlabeled bound follows by weighted Cauchy-Schwarz.

[Price cell comparison](CELL_CURRENT.md) gives a sufficient local integral criterion using both dissipations.

## Gap

Even for the reference alone this yields an integral against $q$
of the conditional second moment, not a bound after multiplication
by an arbitrary conditional entropy difference relative to its total
energy. Concentration of that difference on exceptional price sets
is not excluded. No conclusion of general path uniqueness follows.
