# Weak scalar limits suffice for ancient rigidity

[A finite-window defect](WINDOW_DEFECT.md) detects nonconstant solutions using one inverse-level observable.

## Result

Let $P_s=H_{xx}$, $H=VP/\int VdP$, on the whole past $s<0$,
with fixed Borel $0<a\le V\le b<\infty$ as in
[the excess estimate](FROZEN_EXCESS.md). Write $M=\int VdP$.
Suppose along **one** sequence $R_n\to\infty$ the scalar functions
$M(R_n^2 s,R_n x)$ converge in distributions to a function invariant
under all backward parabolic dilations. Then the entire probability
kernel is constant almost everywhere. The same holds for a limit
depending on time alone. No density or gradient control of $P$ is
assumed. This is a result for the frozen equation, not the calibrated
equation with a price atom.

In particular it suffices to have
$$
 (2s\partial_s+x\partial_x)M(R_n^2 s,R_n x)\to0
$$
distributionally, with derivatives acting on the rescaled functions.
Indeed take a weak-star subsequence. A zero distributional dilation
derivative implies dilation invariance by changing to
$(\log\sqrt{-s},x/\sqrt{-s})$. Alternatively, two asymptotic
invariances under fixed dilation factors with irrational log ratio
suffice by density and continuity of dilation on distributions.

## Strong compactness of level CDFs without a gradient bound

Consider any sequence of solutions on a common open cylinder with
the same level bounds. Push forward to $[a,b]$ and use the Hilbert
space $E$, compact convex CDF set $K$, and tilt map $\Phi$ of the
excess estimate. Let $F_n$ be the level CDFs and $G_n=\Phi(F_n)$.
By weak compactness on bounded subcylinders take limits $F,G$ in
local weak $L^2$. Both take values in $K$ by closed convexity.
We have $F_s=G_{xx}$, initially without knowing $G=\Phi(F)$.

On an interior cylinder normalize primitives
$(U_n)_x=F_n$, $(U_n)_s=(G_n)_x$ by the construction in the excess
proof with the same bump and initial integration date.
They are precompact in local $L^2(E)$. Indeed space smoothing with
a fixed smooth compact kernel at scale $\delta$ costs $O(\delta)$
there, and time smoothing at scale $\delta^2$ afterwards costs the
same by the derivative equation. At fixed smoothing scale the
results are equicontinuous. Their values lie in a fixed multiple
of the closed convex hull of $K\cup(-K)\cup\{0\}$, by the explicit
integral construction and bounded integration lengths. This set is
compact by approximating $K$ by finite nets and taking convex hulls
in the finite-dimensional spans. Arzelà-Ascoli and approximation
give the claim. Pass to a strong limit $U$ with $U_x=F,U_s=G_x$.

For any fixed reference CDF $C$ let $J=\Phi(C)$ and take its
self-adjoint Lyapunov metric $B_J$ from the excess proof.
For every smooth compact scalar test $\chi$ the local identity is
$$
 \int\chi\langle B_J F_n,G_n\rangle
 =\tfrac12\int\chi_s\langle B_J U_n,U_n\rangle
 -\int\chi_x\langle B_J U_n,G_n\rangle .
$$
This follows by convolution and integration by parts. The right
side converges to the same expression for the limits by strong-weak
pairing. Consequently the products on the left converge in
distributions to $\langle B_J F,G\rangle$. No compactness of the
unit ball of $E$ has been used.

Extract also a weak-star limit $D$ of $\|F_n\|^2$. For nonnegative
tests pass to the limit in the constant-reference secant bound to get
$$
 D-2\langle F,C\rangle+\|C\|^2
 \le 2b\langle B_J(F-C),G-J\rangle
$$
a.e. Take a countable dense subset of $K$ first so the exceptional
set is common. At each remaining point let $C$ approach the value
of $F$ there. Uniform metric bounds give $D\le\|F\|^2$.
The reverse inequality follows by weak lower semicontinuity against
nonnegative tests. Hence $F_n\to F$ strongly in local $L^2(E)$,
and $G=\Phi(F)$ by Lipschitz continuity. The scalar means converge
strongly too. The limiting CDF equation recovers the measure equation
on the compact level interval by integration against level derivatives
and equality of total masses. This argument works at arbitrary finite
contrast and for atoms.

## From similarity of the mean to similarity of a kernel

Apply the compactness result on an exhaustion to the given dilations.
The limit level kernel $Q$ is ancient and has the prescribed mean
$M_\infty$. Suppose this mean is dilation invariant. Then every
$Q_\tau(s,x)=Q(e^{2\tau}s,e^\tau x)$ has the same mean. Therefore
their logarithmic averages
$$
 \bar Q_T=T^{-1}\int_0^T Q_\tau\,d\tau
$$
are exact solutions: the equation is linear with the **common**
denominator. This step would fail for arbitrary averages of solutions.
Extract a weak-star limit as measure kernels on the compact level
interval, using the dual of $L^1_{\rm loc}$ tests with continuous
level dependence on each bounded box. Probability normalization
and the mean pass to the limit. The equation passes as well since
the fixed coefficient $1/M_\infty$ is bounded measurable. For a
fixed shift $h$, the variation distance of the shifted and original
averages is at most $2|h|/T$ in the full variation norm. The limit
is invariant under every dilation, first for rational log shifts
and then by continuity of testing. [Backward similarity rigidity](BLOW_UP.md)
makes this averaged kernel constant. Its mean is $M_\infty$, hence
$M_\infty$ itself is constant.

It follows that the **unaveraged** limit $Q$ is constant by the
constant-mean heat argument of [the level proof](LEVEL_METRIC.md).
If the limiting mean depends only on time, the same argument applies
immediately after changing time by the integral of $1/M_\infty$,
whose image contains a full past half-line by the uniform bounds.

## Return to the original scales

Strong local CDF convergence gives vanishing excess on the unit
backward cylinder. For the open top time zero, first remove a
strip of time length $\eta$ and then let $\eta$ decrease to zero,
using the uniform CDF bound. Thus $e(R_n)\to0$ for the original
kernel. The excess iteration identifies the original level law,
and the fixed-mean heat argument identifies the entire kernel.

## A uniform obstruction in finitely many scalar tests

There are finitely many smooth compact tests $\chi_i$ on the past
half-plane and $\delta>0$ depending only on the level interval and
the excess threshold such that every nonconstant ancient solution
satisfies, for all sufficiently large $R$,
$$
 \max_i\left|\langle (2s\partial_s+x\partial_x)
 M(R^2s,Rx),\chi_i\rangle\right|\ge\delta .
$$
Indeed normalized ancient level solutions with unit-scale excess
at least the threshold form a compact family in local strong CDF
topology by the first part, including closedness of the excess by
the strip argument. No member has a dilation-invariant mean by the
averaging argument. Nonzero test pairings thus give an open cover,
with a finite subcover and positive minimum of the maximum absolute
pairing. If the family is empty rigidity already holds. The excess
iteration puts every sufficiently large dilation of a nonconstant
solution in this family. This conclusion does not establish that
the finitely many defects vanish simultaneously on some sequence.
The existence of such scales remains open here.
