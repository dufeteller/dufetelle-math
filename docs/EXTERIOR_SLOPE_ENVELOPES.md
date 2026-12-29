# Integrable slope envelopes on exterior price intervals

## Conditional theorem

Keep the bounded elliptic joint point setting of
[local target patches](LOCAL_TARGET_PATCHES.md), including the
ordinary uniform first Wasserstein Lipschitz bound on the reference
factor sections, bounded drift, strip and entropy inputs, and the
bounded Lipschitz spatial profile with monotone Lipschitz outer
multiplier. Replace the pointwise target slope decay by the following
alternative in addition to (H).

On each outward ray, at every sufficiently large dyadic $L$, there
is a nonnegative function $G_L$ on $[L/4,4L]$ with a common bound
and a common Lipschitz constant such that for small times
$$
 \frac{|\partial_l a(t,x_l)|}{2a(t,x_l)}\le G_L(l)
 \quad\text{a.e.},\qquad
 \int_{L/4}^{4L}G_L(l)\,dl=o(\log L).
$$
Here $x_l=x_0\pm l$. The little-oh bound is uniform over both rays.
Then the one-time joint laws and the trajectory laws agree.
The envelope is independent of time, while the target may be
measurable in time. No pointwise decay of its slope is required.

For example, with $|\beta_j(t)|\le1$ measurable and a smooth bump
$\psi$ supported in $(-1/4,1/4)$ of absolute value at most one,
$$
 a(t,x)=2+\sum_{j\ge2}\beta_j(t)\psi(|x-x_0|-2^j)
$$
meets the envelope condition. A fixed multiple of the sum of
translated $|\psi'|$ works, with bounded mass per shell.
For nonconstant bumps and all amplitudes one, the slope does not
decay. This illustrates the target hypothesis only.

## 1. Excess comparison on a spatial patch

Use the scalar price diffusion on an outward ray with drift
$b=\pm a/2$ in the outward coordinate. Fix $l\in[L/2,3L]$
and set $d=c_0 L$ with small fixed $c_0$. As in local target
patches start at the first hit of $l-d$, with remaining time $u$.
Extend the variance by constant continuation outside
$[l-Ad,l+Ad]$, with $A$ large fixed from Gaussian bounds and
$c_0$ small enough to stay inside the envelope interval. Extend
the envelope outside this patch by linear ramps down to zero
over unit distances. Denote the result by $G$ and its mass by
$M$. The bounds and Lipschitz constants remain uniform and
$M=o(\log L)$.

First consider the extended transition. Write $X$ for displacement
from its starting point and $f(X)=(X-d)_+$. The drift perturbation
identity from [upper hazard](SCALAR_UPPER_HAZARD.md) gives
$$
 (d/2) E f(X_u)\le E[f(X_u)\int_0^u\sigma\,dW]
 =E[1_{\{X_u>d\}}\int_0^u a_s e^{D_s}\,ds],
$$
where $\sigma=\sqrt a$, and
$$
 D_s=\int_s^u(b_x-\sigma_x^2/2)\,dv+
                   \int_s^u \sigma_x\,dW .
$$
The first inequality uses the bounded drift. Initially smooth the
variance in space and approximate the payoff by smooth functions
with bounded first derivative, passing to the payoff by dominated
convergence and the atomless terminal law. For convolution radius
$\lambda$ the smoothed logarithmic slope is bounded by the local
supremum of $G$ within $\lambda$, by positivity of the convolution.
This enlarged envelope is uniformly Lipschitz and its mass tends
to $M$ at fixed patch as $\lambda\downarrow0$. Use it in the
following argument before passing to the limit.

Up to a bounded factor $e^{D_s}$ is the stochastic exponential
with integrand $\sigma_x$ on $[s,u]$. The new drift equals
$b+1_{[s,u]}a_x/2$ and is bounded above by $b+aG$ throughout.
Scalar pathwise comparison therefore bounds the tilted tail
by the tail with drift $b+aG$. All spatial arguments of $G$
here are in the original outward coordinate. Under the original
extended diffusion the likelihood of this last drift is
$$
 \exp\left(
 J(X_u)-J(X_0)-
 \int_0^u (bG+\tfrac12 aG'+\tfrac12 aG^2)\,dv\right),
$$
where $J$ is the primitive of the translated envelope in displacement
coordinates. This follows by Itô's formula, with Lipschitz $G$
handled by smooth approximation. The likelihood is bounded above
by $\exp(M+C u)$ since $G,G'$ are uniformly bounded. Thus after
removing the smoothing by spatial stability and uniform integrability,
$$
 \widetilde C_u(l)\le C e^M (u/d)\widetilde Q_u(l).
$$
Here the tilde denotes the extended transition, $C$ the expected
positive excess and $Q$ the tail. Using a positive-part payoff is
essential to this proof: the tilted quantity is an increasing event
to which scalar comparison applies.

## 2. Removing the patch

For the true and extended processes coupled until exit, the
probability of exit is at most $C\exp(-c(A-1)^2 d^2/u)$.
The difference of their excesses is bounded by
$C\sqrt u\exp(-c'(A-1)^2d^2/u)$ by Cauchy-Schwarz and the second
moment of displacement from the starting point. The true tail is
at least $c\exp(-C d^2/u)$ by the Gaussian lower kernel. Choose
$A$ large so the probability error is bounded by a constant times
the true tail and the excess error by a constant times $u/d$
times that tail. This choice is independent of the envelope.
Integrating the transition inequality over the hitting time gives
$$
 g(t,l)=Q_t(l)/C_t(l)\ge c e^{-M} L/t ,
 \qquad L/2\le l\le3L .
$$
Use the maximum envelope mass bound on the shell, so for each
$\epsilon>0$ this is at least $c_\epsilon L^{1-\epsilon}/t$.

## 3. From excess to a comparison of laws

The [level flux identity](EXCESS_LEVEL_FLUX.md) under ordinary
factor transport gives, with $k=a q/(2C)$,
$$
 \int_s^{2s}\int_{L/2}^{3L} g k v\,dl\,dt\le C L^3/s
$$
for reference multiplier variance $v$. A peak above $2d_*$ on
$[L,2L]$ forces an interval of fixed positive width with $v>d_*$
by spatial Lipschitz continuity. On that interval the cutoff
calculation in section 3 of level flux gives
$$
 \int g k\ge c_{d_*,\epsilon} L^{3-3\epsilon}/t^3 .
$$
Indeed it bounds the integral below by a multiple of the middle
integral of $g^3$ minus a fixed cutoff cost. The fraction of slab
dates with such a peak is therefore at most
$C_{d_*,\epsilon}s L^{3\epsilon}$. For the window up to $s^{-P}$
choose $0<3P\epsilon<1$ and sum dyadically. The result tends to
zero. Bounded ranges away from zero use the compact argument of
[integrated shell comparison](INTEGRATED_SHELL_CLOCK.md).
This proves the growing-window condition of
[polynomial localization](POLYNOMIAL_PRICE_WINDOWS.md), giving
entropy zero, then one-time equality and finally path-law equality
by the retained strip assumptions.

This alternative permits sparse persistent slopes but does not
cover every target in (H). The comparison still requires the
factor transport, ordering, ellipticity and entropy hypotheses.
It is an analytical argument without Lean verification.

[Periodic exterior targets](PERIODIC_EXTERIOR_TARGET.md) treats repeated slopes by ordering killed transitions one period apart.
