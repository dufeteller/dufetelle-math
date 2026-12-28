# Comparison with a moving exponential scale in price

> **Scope correction.** [Necessary wing growth](NECESSARY_WING_GROWTH.md) rules out a uniformly bounded reference mean on either wing for the exponential examples under its assumptions. This also excludes an affine log-mean scale. The coefficient checks below do not establish applicability to those examples.

## Statement

Let $X_0=x_0,Y_0=y_0$ and use (H), unit factor noise, bounded
Borel factor drift uniformly Lipschitz in $y$, and correlation
$|\rho|\le\kappa<1$ uniformly Lipschitz in $y$. Let $c(x_0)=y_0$
with bounded first and second continuous derivatives on the line.
Write $z=y-c(x)$, $W=e^z$, $B=\sqrt W$ and assume
$$
 c_- e^y\le V(t,x,y)\le c_+ e^y,\qquad
 |\partial_y V|\le C e^y,\qquad
 c_0 e^{c(x)}\le m,n\le C_0 e^{c(x)} . \tag{1}
$$
Here $m,n$ are the competitor and reference conditional means.
Thus $A=aV/m$ and $A_r=aV/n$ are comparable to $W$.
This permits both means to vanish asymptotically in one price
wing and grow without bound in the other, for instance with
$c(x)=y_0+\nu(x-x_0)$. Comparability to the same scale is extra.

Take a smooth nonnegative function $j$ equal to $|z|$ for
$|z|\ge2$, let $w_0=e^{Lj(z)}$ for fixed $L>4$, and use
a bounded smooth $Z(z)$ equal to $z$ near zero, constant on
each exterior ray, with $|Z|\asymp\min(1,|z|)$.
In the translated factor coordinate assume
$$
 \sup_x\|B w_0 R\|_2\le C t^{-1/4},\qquad
 \sup_x\|Z B w_0R\|_2=o(1)
$$
near zero. On each positive strip require approximation of
$R(t,x,z+c(x))$ uniformly in $(t,x)$ in $L^2_z(W w_0^2 dz)$
by nonnegative smooth profiles compactly supported in $z$ with
bounded first time and first and second spatial derivatives.
All suprema over sections are essential.

Then all such calibrated competitors agree with the reference at
every date. Uniqueness in law for the fixed reference dynamics
from the given point gives equality on path space. No competitor
density is assumed. The proof uses a different conjugation from
[weighted mixed comparison](WEIGHTED_MIXED_DUALITY.md).

## 1. Symmetric price operator

Let $P_0=-\partial_{xx}+1/4$, $T=\partial_x-1/2$.
Use the positive spatial operator $\mathcal P=B P_0 B$ and write
$H=T^*B$ for composition with multiplication by $B$. Thus
$\|H\phi\|_2^2=\langle\phi,\mathcal P\phi\rangle$.
Since $B_y=B/2$, $\partial_y(H\phi)=H\phi_y+H\phi/2$.
Use trace norm
$\|g\|_{\mathcal H}^2=\|g\|_2^2+\|g_y\|_2^2+\|Hg\|_2^2$,
defined by completion of compact smooth tests.

For the backward equation
$$
 -2\phi_t+K\mathcal P_N\phi-\phi_{yy}+\lambda(t)\phi=f
$$
replace $B$ by $B_N=\exp(\tau_N(z)/2)$ with a smooth truncation
equal to $z$ on $[-N,N]$, constant beyond $[-N-2,N+2]$,
bounded by $N+2$ in absolute value, with uniformly bounded first
and second derivatives. Use $\lambda\ge0$ bounded on the test
interval, independently for each component. The identities
$H_N=T^*B_N$, $\mathcal P_N=H_N^*H_N$ persist and
$$
 \|[\partial_y,H_N]\phi\|_2\le C\|H_N\phi\|_2 .
$$
Indeed $B_{N,y}/B_N$ and its price derivative are bounded and
$\|B_N\phi\|\le2\|H_N\phi\|$. After time reversal, testing by
$\mathcal P_N\phi$ gives a time derivative of $\|H_N\phi\|^2$.
In the factor term integrate once in $y$ and use
$$
 \langle-\phi_{yy},\mathcal P_N\phi\rangle
 =\|H_N\phi_y\|^2+
 \langle H_N\phi_y,[\partial_y,H_N]\phi\rangle+
 \langle[\partial_y,H_N]\phi_y,H_N\phi\rangle .
$$
Thus the error is bounded by $C\|H_N\phi_y\|\|H_N\phi\|$.
The same tests as in weighted mixed comparison give uniform
bounds for the supremum of the truncated trace norm, and the
space-time norms of $\mathcal P_N\phi,\phi_{yy},H_N\phi_y$,
by $C_K(\|f\|_2+\|g\|_{\mathcal H})$ with smooth compact terminal
data $g$ and $N$ large on its support. In detail the first test
and Young give the bounds on $H_N\phi,\mathcal P_N\phi,H_N\phi_y$
by Grönwall. Testing by $\phi$ gives the ordinary norm, then
moving the price term to the right and testing by $-\phi_{yy}$
gives the remaining bounds. For each fixed truncation the estimates
control $H^2$ in space by expanding $\mathcal P_N$ and interpolation.
Continuation from $B_N=1$ through powers $B_N^\theta$ gives
existence as in the linked proof.

For zero terminal data retest by $2K\mathcal P_N\phi$.
The commutator costs $C_K\sqrt h\|f\|_2^2$ on length $h$.
Replacing $H_N\phi_y$ by $\partial_y(H_N\phi)$ costs the same.
Consequently
$$
 \|K\mathcal P_N\phi\|_2^2+
 2K\|\partial_y(H_N\phi)\|_2^2\le(1+C_K\sqrt h)\|f\|_2^2 . \tag{2}
$$

## 2. Forward multiplication and the dual pairing

For $d=p-r$, $L_p=A p-A_r r$, $J_p=\rho(\sqrt A\,p-\sqrt{A_r}\,r)$,
set
$$
 w=e^{Lc(x)}w_0,\quad v=e^{x/2}Bw d,\quad
 U=e^{x/2}wL_p/B,\quad J=e^{x/2}wJ_p .
$$
The conjugated price and mixed terms before differentiating $w$
are $-BwP_0(BU/w)$ and $2Bw T\partial_y(J/w)$.
Their principal parts are $-\mathcal P U$ and $2BT\partial_y J$.
The dual mixed derivative is therefore $-2\partial_y(H\phi)$.
The identity $w=e^{Ly}$ on $z\ge2$ is essential: $w_x/w$,
$w_{xx}/w$ and the derivative in $y$ of $w_x/w$ are bounded
and supported where $B$ is bounded above. In the price commutator
integrate the derivative on $BU$ onto $B\phi$ and the bounded
coefficient. The mixed commutator gives terms paired with
$H\phi$, $B\phi$, or $B\phi_y$ with the last coefficient
supported where $B$ is bounded. All cost at most
$C(\|U\|+\|J\|)\|\phi\|_{\mathcal H}$ at a fixed date.
The factor terms besides $v_{yy}$ are first and zeroth order
with bounded multipliers by bounded relative factor derivatives.
Multiplying additionally by $Z$ gives the same lower order
estimates on the original fluxes because its derivatives are
supported in a bounded $z$ region.

For principal pairs satisfying
$\langle U,v\rangle-\|J\|^2\ge c_1\|v\|^2$ and
$\|U\|\le M\|v\|$, choose $K$ so large that
$1-2c_1/K+M^2/K^2<1$. Then (2) gives the same strict short-time
dual contraction as in weighted mixed comparison, provided the
truncation limit is justified. The trace estimate uses $\mathcal H$
and its dual. We detail that limit since a price-dependent cutoff
in $z$ applied directly to a rough solution would produce uncontrolled
terms.

## 3. Order of regularization

First smooth the **original** difference and its fluxes by a compact
factor mollifier of radius $\epsilon$, then apply the multipliers.
For fixed $\epsilon$ all these smoothed quantities are space-time
$L^2$ even after any fixed exponential weight in $|x|+|y|$.
Indeed the absolute smoothed measures at fixed price have factor
$L^2$ norm bounded by $C_\epsilon q$ times conditional exponential
moments. Squaring, using conditional Jensen and $\|q\|_\infty\le
Ct^{-1/2}$ gives an integrable bound by the Gaussian price marginal
and Brownian factor tails, using Cauchy-Schwarz for their product.
This also covers the original flux measures by (1).

Now send $N$ to infinity for fixed $\epsilon$. In the weak pairing
use the truncated principal operators, leaving errors supported on
$|z|>N$. Expanding both operators, all coefficients of these errors
grow at most as $C\exp(C(|x|+|y|))$ independently of $N$.
The ordinary space-time $H^2$ norm of the dual test is bounded
by $C_K e^{C N}$ for unit forcing and zero terminal data, or
unit compact terminal norm and zero forcing, by the explicit
bounds on $B_N^{\pm1}$ and their relative derivatives.
Since $|z|\le C(1+|x|+|y|)$ the weighted tails for fixed
$\epsilon$ beat this exponential. The same argument applies to
lower order pairings outside the truncation region. On $|z|\le N$
use the uniform bounds of section 1. Ordinary compact test
approximation for fixed $N,\epsilon$ is justified by the stated
weighted integrability. This proves the dual estimate before
removing factor smoothing.

For the diagonal fluxes the normalized multipliers are $A/W$ and
$\rho\sqrt{A/W}$. They have a uniform strict gap and are uniformly
Lipschitz in the factor. The smoothing errors in the normalized
fluxes have norms bounded by $C\sqrt\epsilon\,t^{-1/4}$ at each
date, using local comparability of all weights and the preceding
moment estimate with mollifier norm $O(\epsilon^{-1/2})$.
The same holds for the factor drift. The reference forcing in
both normalized fluxes is bounded before smoothing by
$$
 C e^{x/2+Lc(x)}B w_0 r\, |m-n|e^{-c(x)} .
$$
By the reference hypotheses the squared forcing norm is bounded near zero by
$C t^{-1}\int q |m-n|^2 e^{-2c(x)}dx\le C'$.
The price supremum used here is
$\sup_x e^{x+2Lc(x)}q_t(x)\le Ct^{-1/2}$.
For the last integral subtract $V(t,x,c(x))$ and use
$|V-V(t,x,c(x))|e^{-c(x)}\le C(1+e^z)|Z|$,
conditional Jensen and the fourth displacement moments of both
coordinates. These follow from the scalar marginal and the bounded
factor drift. Local weight comparability gives the same estimates
after smoothing.

The dual estimate and weak compactness now give $v\in L^2$.
For restarting short intervals at positive dates use the bound
on the dual trace by the $L^2_x$ norm of the absolute price
marginal as in weighted mixed comparison. Moreover the smoothed
traces converge in $\mathcal H^*$ at each fixed date: testing the
factor convolution against a unit test uses
$|g(x,y+a)-g(x,y)|\le\sqrt{|a|}\|\partial_y g(x,\cdot)\|_2$
and the relative factor derivatives of the weight. The resulting
price integral is bounded by Cauchy-Schwarz. This applies also
to the extra multiplier $Z$. Once weighted integrability holds,
the normalized fluxes are in $L^2$ by the diagonal decomposition.
Factor convolution followed by weighting converges strongly there
by translation continuity and local weight comparability.
Thus the same dual estimates pass to the actual fluxes, including
the projected pairs below, by first fixing positive endpoints.
For the unscaled estimates one may also start at zero since the
smoothed initial difference vanishes.

## 4. Initial equality and continuation

The short-time estimate with the above additive forcing gives
space-time and terminal dual norms at most $C\sqrt t$ for $v$
and $Zv$ on $[0,t]$, as in weighted mixed comparison.
Use $(v,t^{-\alpha}Zv)$ with $1/4<\alpha<1/2$.
Writing $l=\int Vd\,dy$ and subtracting the center level shows
that $e^{x/2+Lc(x)}e^{-c(x)}l$ has factor functional norm
$O(t^\alpha)$ on this pair since $(1+e^z)/(Bw_0)\in L^2_z$.
The relative rank errors are therefore bounded by
$C(t^{\alpha-1/4}+\sup_x\|Z B w_0 R\|_2)=o(1)$.
The strict gap persists. The extra lower order coefficient
$C(1+t^{-\alpha})$ is square integrable. The second component
has nonnegative damping $2\alpha/t$. Apply the dual contraction
from positive dates and let the left endpoint decrease to zero
using the vanishing scaled traces. This proves initial equality.

On a remaining strip take an approximant $S$ of error at most
$\delta$, put $s=S+\delta/w_0^2$, $n_s=\int Vs$ and
$w_1=e^{Lc(x)}/\sqrt s$. This replaces $w$ in section 2 and is
a constant multiple of it outside bounded $z$. Its relative
derivatives needed there are bounded for fixed approximation.
The weighted error gives
$\|(R-s)B/\sqrt s\|_2\le C\sqrt\delta$,
$|n_s-n|\le C\delta e^{c(x)}$ and $\int s=1+O(\delta)$.
Both $\int Ws$ and $\int s/W$ are uniformly bounded by the
weighted approximation and exponential decay of $1/w_0$.

For $v_1=e^{x/2}Bw_1d$, the common projected pair is
$$
 U_0=e^{x/2}Bw_1(A/W)(d-sl/n_s),\qquad
 J_0=e^{x/2}Bw_1\rho\sqrt{A/W}(d-sl/n_s).
$$
Writing $F=d/s$, its price pairing is
$e^{x+2Lc(x)}(a/m)(\int VsF^2-l^2/n_s)$.
As in weighted price duality, the zero mean $\int sF=0$ and
the two bounds on $\int W^{\pm1}s$ imply a lower bound
$c_1\|v_1\|_2^2$ in each section. The mixed square is bounded
by $\kappa^2$ times that pairing. The replacement errors have
relative norm $O(\sqrt\delta)$ by the preceding estimates.
The remaining unnormalized mixed term is
$(1-\theta)(l/n_s)\rho\sqrt A\,s$ with
$\theta=\sqrt m/(\sqrt m+\sqrt n)$. Its factor derivative
multiplied by $e^{x/2}w_1$ costs at most $C_\delta\|v_1\|_2$,
since $\int Ws$ is bounded and $s$ has bounded relative factor
derivative. After multiplication the price derivative pairs
against $H\phi$ and the commutator against $B\phi$,
both controlled by the dual trace norm. Thus this term is first
order exactly as in common projection. Short-interval iteration
proves equality on the whole strip. Continuity and occupation
give the claimed conclusions.

The common moving scale in (1), reference concentration and
approximation are additional restrictions. This is a separate
unit-noise bounded-drift result. It does not settle general
exponential models or the primitive (H), (L), (C) problem.
It is analytical without Lean verification.

[A linear loss in the competing scale](LINEAR_MEAN_LOSS.md) derives reference comparability and permits an unbounded competing ratio under additional spatial correlation regularity.
