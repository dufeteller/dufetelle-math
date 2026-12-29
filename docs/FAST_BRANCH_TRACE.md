# Fast oscillations across distinct optimal branches

## A strong mean trace without phase agreement

Use [common tangent charts](COMMON_TANGENT_CHART.md) with a joint
point start, bounded multiplier, bounded factor volatility and drift
of at most linear growth. Here restrict the target to $a(t,x)=a(t)$
measurable between positive constants. Allow
$$
 V(t,x,y)=V_0(x,y)+\sum_{j=1}^N h_j(t) B_j(x,y)
$$
with bounded locally Lipschitz spatial functions and bounded measurable
time functions. Assume
$$
 H_j(t)=\int_0^t a(u)h_j(u)\,du=o(t^2).
$$
For example $h(t)=\sin(t^{-\beta})/a(t)$ works for $\beta>1$
by integration by parts. No monotonicity or agreement on level
sets is needed.

On any common extraction with limiting chart $Z$, for each law,
compact price interval $J$, $0<\delta<1$ and finite $p\ge1$,
$$
 \int_\delta^1\int_J |m_i(Ts,x)-Z'(x)^2|^p\,dx\,ds\to0.
$$
Hence the difference of the means tends to zero in the same norm
without extraction. This does not claim that individual draws of
the multiplier concentrate.

## 1. Cancellation tested against the conditional law

Write $P(t,x,dy)$ for either conditional section. For any smooth
compactly supported $g(x,y)$ let
$$
 F(t)=\int dx\int P(t,x,dy)g(x,y).
$$
Then $F$ admits a locally absolutely continuous representative at
positive times with $|F'(t)|\le C_g t^{-2}$ near zero.
Indeed the calibrated price marginal has Gaussian density $q$
with mean $x_0-A(t)/2$ and variance $A(t)=\int_0^t a(u)\,du$
(by the scalar forward equation, or the characteristic function).
Apply the joint weak equation to $g/q$. On any closed positive
time interval time regularization is legitimate since the test is
absolutely continuous in time in the spatial $C^2$ norm with fixed
compact support. On that support
$$
 q|\partial_t(1/q)|+q|\partial_{xx}(1/q)|\le Ct^{-2},
 \qquad q|\partial_x(1/q)|\le Ct^{-1}.
$$
These follow directly from the Gaussian formula. All generator
coefficients are bounded on the support by the local mean bounds.
Integrating against $q\,dx\,P$ proves the estimate without any
derivative of a conditional moment.

Consequently
$$
 T^{-1}\int_{\delta T}^T a(t)h_j(t)F(t)\,dt=o(1)
$$
by integration by parts, since the boundary term is
$O(\sup |H_j|/T)$ and the integral term is
$O(\sup |H_j|/T^2)$ on this interval.
Uniform approximation extends the statement to continuous compact
tests. It applies also to $g=1_J B_j$ by approximating the interval
in Lebesgue measure and cutting off the factor. The integrated
conditional tail is negligible by the Gaussian bound in
[averaged factor comparison](AVERAGED_FACTOR_COMPARISON.md).
Explicitly the reciprocal marginal density costs at most
$C\exp(C_J/t)$ on $J$, whereas the unconditional factor tail beyond
$M$ costs at most $C\exp(-cM^2/t)$ for large $M$ by bounded
volatility, linear drift growth and the martingale maximal bound.

## 2. Equality in the square-root bound

The rescaled functions $a(Ts)h_j(Ts)$ tend weak-star to zero by
the primitive bound, first on intervals then by density. Thus the
effective horizontal covariance is $\bar a(s)V_0(x,y)$.
By section 1 of [effective dispersion](ORDERED_MULTIPLIER_TRACE.md),
which does not use ordering, and the tail bound,
$\int P(Ts,x,dy)V_0(x,y)$ converges strongly in integrated absolute
value to $d(x)=Z'(x)^2$. Step 1 therefore gives
$$
 \int_\delta^1\int_J a(Ts)(m_i(Ts,x)-d(x))\,dx\,ds\to0.
$$
The chart hypotheses give convergence of the spatial primitives of
$\sqrt{m_i(Ts,\cdot)}$ to $Z$ uniformly in essential horizon on
this interval, since the time displacement is bounded by
$|\log\delta|\sup_{\delta T\le t\le T}t\|Z_{i,t}\|_{\infty,J}$
for endpoints in $J$. Hence the spatial integral of
$Z'(\sqrt{m_i}-Z')$ tends to zero uniformly in essential horizon,
by approximating $Z'$ by interval step functions in $L^1$.
This remains true after time integration with weight $a(Ts)$.
Subtracting twice this last integral from the preceding display gives
$$
 \int_\delta^1\int_J a(Ts)(\sqrt{m_i(Ts,x)}-Z'(x))^2\,dx\,ds\to0.
$$
Ellipticity and local boundedness give the assertion.

## 3. Why the distinction matters

Take $a=\eta=1$, zero correlation, initial point $(0,0)$ and
$V_0=2+\min(y^2,16)$, $B=\tanh y$, $h=\sin(t^{-2})$.
The effective control problem in chart coordinates has two distinct
optimal factor endpoints on an open price interval. To see this,
normalize the horizon to one and the squared control budget to
$r^2$ (at horizon $s$ the corresponding minimum action is
$r^2/(2s)$). For a factor path starting at zero with
$E=\int_0^1|\dot y|^2$, the maximum horizontal displacement squared is
$$
 (r^2-E)\int_0^1 V_0(y(u))\,du
 \le (r^2-E)(2+4E/\pi^2).
$$
The first identity is Cauchy-Schwarz with optimal horizontal control
proportional to $\sqrt{V_0}$. The bound follows from Dirichlet
Poincaré on $[0,2]$ after even reflection at one.
For $\pi/\sqrt2<r<3$ the maximum occurs at
$E=(r^2-\pi^2/2)/2>0$. Both paths
$y(u)=\pm\sqrt{8E}\sin(\pi u/2)/\pi$ attain it and stay below
the cutoff in absolute value. Thus the reach is
$L(r)=(r^2+\pi^2/2)/\pi$ there. Calibration of the tangent
requires $Z(r)=L(r)$, and both endpoints have
$V_0=4r^2/\pi^2=Z'(r)^2$.
Yet the two instantaneous multiplier values differ whenever the
sine is nonzero. Its phase law is nontrivial, for instance its
second moment tends weak-star to $1/2$ by the double-angle formula.
The phase agreement test therefore cannot follow from this effective
control problem alone.

This example concerns the tangent optimization. Existence of charts
for an actual law in the example is not asserted. The result is
analytical, without Lean verification, and gives neither positive-time
uniqueness nor a counterexample to uniqueness under (H), (L), (C).

[Full target extension](FULL_TARGET_BRANCH_TRACE.md) removes the spatial restriction on the target.
