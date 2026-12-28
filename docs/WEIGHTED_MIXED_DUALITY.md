# Correlated comparison with a multiplier tending to zero or infinity

> **Scope correction.** [Necessary wing growth](NECESSARY_WING_GROWTH.md) rules out a uniformly bounded reference mean on either wing for the exponential examples under its assumptions. This also excludes an affine log-mean scale. The coefficient checks below do not establish applicability to those examples.

## Theorem

Use [weighted price duality](UNBOUNDED_PRICE_MULTIPLIER.md)
with the following changes.

* Allow $0<W(y)<\infty$ without a uniform lower or upper bound.
  Keep $cW\le V\le CW$ and $|W'|+|\partial_y V|\le CW$.
  Take $w=\exp(L\sqrt{1+y^2})$ with $L>2C+2$. Both $W$ and
  $1/W$ then grow at most exponentially with rate $C$.
* Require $0<m_*\le m,n\le m^*<\infty$ for the conditional means
  of both laws. Allow any instantaneous correlation
  $|\rho(t,x,y)|\le\kappa<1$ uniformly Lipschitz in $y$.
* Keep the scalar Gaussian marginal bounds, full (H), joint point
  start, unit factor diffusion, bounded factor drift uniformly
  Lipschitz in the factor, and both reference assumptions of the
  linked note with this $w$. In particular the center here is
  fixed at the initial factor.

Then the one-time laws coincide, without prescribing a competitor
density. If the fixed-reference dynamics are unique in law from the
given start the path laws also coincide. The multiplier hypotheses
include $V=e^y$ with $W=e^y$. This example does **not** verify the
mean or reference assumptions for an exponential factor model.

## 1. The mixed estimate with two-sided truncation

Write $P_0=-\partial_{xx}+1/4$, $T=\partial_x-1/2$.
The conjugated mixed operator is $2T\partial_y$.
Use the same dual equation with
$W_N=\min(N,\max(N^{-1},W))$. Define the trace norm by
$$
 \|g\|_{\mathcal H}^2=\int_{\mathbb R^2}
 (|g|^2+|g_y|^2+W(|g_x|^2+|g|^2/4))\,dx\,dy.
$$
For fixed $N$ solve as in the linked proof. Its first test gives
uniform control of $\sup_t\|\sqrt{W_N}P_0^{1/2}\phi\|_2$,
$\|KW_NP_0\phi\|_2$ and $\|\sqrt{W_N}P_0^{1/2}\phi_y\|_2$.
The logarithmic derivative bound still holds for $W_N$.
Testing separately by $\phi$ gives $\sup_t\|\phi\|_2$, and
testing by $-\phi_{yy}$ after moving the price term to the
right gives $\sup_t\|\phi_y\|_2+\|\phi_{yy}\|_2$.
All are bounded by $C_K(\|f\|_2+\|g\|_{\mathcal H})$
for terminal data $g$ compactly supported, taking $N$ large
enough on its support. No unweighted bound on $\phi_{xx}$ uniform
in $N$ is used.

For zero terminal data repeat the test by $2KW_NP_0\phi$ without
absorbing any of the mixed derivative norm. The coefficient error
has absolute value bounded by
$$
 C_K\|\sqrt{W_N}P_0^{1/2}\phi\|_2
       \|\sqrt{W_N}P_0^{1/2}\phi_y\|_2
 \le C_K\sqrt h\|f\|_2^2
$$
on an interval of length $h$. Since $T^*=-\partial_x-1/2$ and
$\|T^*u\|_{L^2_x}^2=\|P_0^{1/2}u\|_{L^2_x}^2$, this yields
$$
 \|KW_NP_0\phi\|_2^2+
 2K\|\sqrt{W_N}T^*\phi_y\|_2^2
 \le (1+C_K\sqrt h)\|f\|_2^2 . \tag{1}
$$
In particular the half-order shift from the log-price drift
is included exactly in the norm.

For the weighted unknown $v$ use normalized principal fluxes
$U,J$ in $-WP_0 U+2T\partial_y(\sqrt W J)+v_{yy}$.
If $\|U\|\le M\|v\|$ and
$\langle U,v\rangle-\|J\|^2\ge c_0\|v\|^2$, then
$$
 \|U-Kv\|^2/K^2+2\|J\|^2/K
 \le (1-2c_0/K+M^2/K^2)\|v\|^2 .
$$
Choose $K$ large first and $h$ small next. By (1) this is the
strict contraction of the earlier short-interval estimate.
In addition to ordinary factor divergences and zeroth order terms
one can pay for $T(\sqrt W F)$ by
$C_K\int\|F(t)\|_2\,dt$ in the dual bound, since the corresponding
weighted first derivative is bounded uniformly in time.
Consequently coefficients of these lower order terms need only
have small $L^2$ time norm on each step.

As before test with a factor cutoff and take $N$ large enough
that $W_N=W$ on its support. The extra cutoff derivative from
the mixed flux pairs $J$ with $\sqrt W T^*\phi$ on the cutoff
annulus and vanishes by the uniform bound. The factor cutoff
acts boundedly on $\mathcal H$ because of the added $L^2$ term.
For compact factor cutoff the price cutoff can be removed first.
The terminal trace bound follows using arbitrary smooth compact
terminal data as before. Thus (3) of weighted price duality holds
with this new trace space and both normalized flux errors.

## 2. Integrability and the initial pair

Write $d=p-r$, $A=aV/m$, $A_r=aV/n$ and
$J_p=\rho(\sqrt A\,p-\sqrt{A_r}\,r)$.
For $v=e^{x/2}wd$ the normalized mixed flux is
$J=e^{x/2}w J_p/\sqrt W$. The product rule produces the extra term
$-2T(\sqrt W(w'/w)J)$, covered above. The normalized diagonal
multipliers are $A/W$ and $\rho\sqrt{A/W}$. Their gap is at least
$(1-\kappa^2)\inf(A/W)>0$. The normalized additive forcing
in either flux is bounded by $C e^{x/2}wr|m-n|$ pointwise.
Its spatial squared norm is bounded at small times by the argument
of section 2 of weighted price duality. Indeed
$|V(t,x,y)-V(t,x,y_0)|\le C(1+W)|Z|$ with
$Z=\tanh(y-y_0)$, so bounded factor drift and Brownian moments
give $\int q|m-n|^2\le Ct$ by Cauchy-Schwarz.

In the factor convolution argument both normalizations commute
up to the same $O(\epsilon)$ pointwise error against the smoothed
positive weighted measure. This follows from local comparability
of $W$, Lipschitz continuity of $\rho$ and the derivative bounds
on $V/W$ and $\sqrt{V/W}$. The normalized extra first-order flux
has the same bounds because $w'/w$ is bounded and Lipschitz.
At positive endpoints the smoothed initial measures are uniformly
bounded in $\mathcal H^*$: for any such signed measure with
absolute price marginal density bounded by $k\in L^2$,
$$
 |\langle\mu,g\rangle|\le\|k\|_2
 \left(\int\sup_y|g(x,y)|^2\,dx\right)^{1/2}
 \le C\|k\|_2\|g\|_{\mathcal H}
$$
by one-dimensional Sobolev embedding. The required bound on $k$
is proved in the linked note using the common price marginal.
This replaces the unweighted $H^{-1}$ argument.

We obtain the same space-time and terminal estimates of order
$\sqrt s$ for $v,Zv$ on $[0,s]$. Multiplication by $Z$ gives an
additional first-order flux $-2T(\sqrt W Z'J)$, already covered.
For the pair $(v,t^{-\alpha}Zv)$ with $1/4<\alpha<1/2$, the
scalar functional $l=\int Vd$ after conjugation has norm at most
$Ct^\alpha$ by the displayed bound on $V-V(t,x,y_0)$ and
$(1+W)/w\in L^2$. Both normalized rank errors thus have relative
norm $O(t^{\alpha-1/4}+\sup_x\|ZwR\|_2)=o(1)$ as in the
linked proof. The pair retains a strict gap and the lower order
terms are bounded by $C(1+t^{-\alpha})$ times the pair norm.
The same nonnegative damping and vanishing initial traces give
equality on an initial interval.

## 3. Continuation

Use a smooth comparable envelope $W$ with bounded relative first
and second derivatives, obtained by convolution if needed.
In the notation of section 4 of weighted price duality take
$s=S+\delta W/w^2$, $n_s=\int Vs$, $w_1=\sqrt{W/s}$ and
$v_1=e^{x/2}w_1d$. The proof there still applies because
$\int s/W$ is uniformly bounded by Cauchy-Schwarz using
$1/(Ww)\in L^2$ and the strip bounds. The projected principal
pair is
$$
 U_0=e^{x/2}w_1(A/W)(d-sl/n_s),\qquad
 J_0=e^{x/2}w_1\rho\sqrt{A/W}(d-sl/n_s).
$$
Writing $F=d/s$ gives
$$
 \|J_0\|_{L^2_y}^2\le\kappa^2\langle U_0,v_1\rangle_y,\qquad
 \langle U_0,v_1\rangle_y
 =e^x(a/m)(\int VsF^2-l^2/n_s)\ge c\|v_1\|_{L^2_y}^2 .
$$
The approximation errors have relative norm $O(\sqrt\delta)$
since $\|w_1(R-s)\|_2\le C\sqrt\delta$.
As in [common projection](COMMON_MIXED_PROJECTION.md),
the remaining unnormalized mixed term is
$(1-\theta)(l/n_s)\rho\sqrt A\,s$ with
$\theta=\sqrt m/(\sqrt m+\sqrt n)$. Differentiate it in the
factor first. Its derivative multiplied by $e^{x/2}w_1/\sqrt W$
has norm at most $C_\delta\|v_1\|_{L^2_y}$ by the relative
derivative bounds on $s,V$ and the Lipschitz bound on $\rho$.
The resulting price derivative is precisely a permitted lower
order term. Derivatives of $w_1$ in price are confined to compact
factor support, where $W$ and $1/W$ are bounded. Factor derivatives
of $w_1$ are bounded relative to $w_1$ globally. This accounts
for all product terms without a derivative of the competing mean.
For small fixed $\delta$ the gap persists. Short-interval iteration
and the usual fixed-law argument give the stated conclusions.

These are extra solution hypotheses, in particular on both
conditional means. Neither the general (H), (L), (C) conclusion
nor a specific exponential model application follows from the
coefficient check alone. This is an analytical proof without
Lean verification.

[Inward drift and variable factor noise](WEIGHTED_INWARD_DRIFT.md) extend weighted mixed duality to an unbounded transport term and nonconstant variance.
