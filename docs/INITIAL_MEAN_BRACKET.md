# An initial mean bracket that allows jumps

## Statement

Take the primitive limits and notation of
[variational initial profiles](VARIATIONAL_MEAN_TRACE.md) with
$\rho_0=0$. Correlation before the limit may be nonzero.
Delete the compactness, continuity and slow-time assumptions on
$M_t=m(t,\cdot)/v$. Require only local two-sided positive bounds
on $M_t$ near zero, automatic for multipliers bounded above and
away from zero on each compact price set uniformly in the factor.
Use the space-time essential envelopes
$$
 M_-(x)=\lim_{\delta\downarrow0}\operatorname{ess\,inf}
       _{0<t<\delta,\ |z-x|<\delta}M_t(z),\qquad
 M_+(x)=\lim_{\delta\downarrow0}\operatorname{ess\,sup}
       _{0<t<\delta,\ |z-x|<\delta}M_t(z).
$$
They are lower and upper semicontinuous respectively. For any
$x$ with $r=|d(x)|<R_*$ and $I_x$ the interval joining $x_0,x$,
$$
 \int_{I_x}\sqrt{M_-/a_0}\le L(r)\le
 \int_{I_x}\sqrt{M_+/a_0}, \tag{1}
$$
where
$$
 L(r)^2=\max_{\int\dot U^2\le r^2,\ U(0)=0}
    (r^2-\int_0^1\dot U^2)\int_0^1 f(U)^2 .
$$
No existence of a trace is needed for (1).

If the envelopes agree almost everywhere in the region $|d|<R_*$,
their common value is determined almost everywhere:
$$
 M(x)=L'(|d(x)|)^2 . \tag{2}
$$
In particular this does not require agreement at every strike.
It permits jumps. The hypothesis on the envelopes is stronger
than pointwise almost-everywhere convergence along fixed prices.

## 1. Continuous barriers

On a fixed compact price interval take continuous positive functions
$b_-<M_-$ and $b_+>M_+$ with strict inequalities also at its
endpoints. By a finite cover, for all sufficiently small times
$b_-\le M_t\le b_+$ almost everywhere on that interval.
Indeed the strict inequalities persist on small price neighborhoods
for the respective space-time essential bounds. Continuous barriers
can approach the two envelopes monotonically on the compact:
take the infimum of $M_-(z)+j|x-z|$ minus $1/j$ and the supremum
of $M_+(z)-j|x-z|$ plus $1/j$, for large integers $j$.
Local positive bounds permit dominated convergence.

For a continuous barrier $b$ let
$Z_b(x)=\int_{x_0}^x\sqrt{b/a_0}$. Its frozen variance matrix in
physical coordinates is diagonal with entries $a_0 F/b,\eta_0^2$.
The corresponding maximum horizontal displacement at length $l$
in $(Z_b,u)$ is $L(l)$ by Cauchy-Schwarz as in the linked proof.
It is continuous and strictly increasing. An optimal outward
horizontal path can be chosen monotone: for a given factor path
choose the horizontal control proportional to $f(U)$ with the
outward sign. Thus crossing a level a little strictly requires
no knowledge of the barrier far beyond that level.

## 2. Lower envelope by an upper probability bound

If $|Z_{b_-}(x)|>L(r)$, choose $l>r$ below $R_*$ still satisfying
that strict inequality with $L(l)$. Use a price interval sufficiently
large for its exits to have exponent less than $-l^2/2$ by the
scalar exponential maximal bound. It suffices to choose it once
for any fixed upper radius between $r$ and $R_*$, taking the
barriers on that interval throughout. Stop also at factor levels
of intrinsic distance larger than $l$.

On this rectangle the actual covariance is bounded above in
quadratic form by the frozen lower-barrier covariance plus
$o(1)$ times the identity as time decreases. Indeed the horizontal
variance uses $1/M_t\le1/b_-$, the vertical variance converges,
and the mixed term goes to zero uniformly in essential bounds.
Smooth the lower-barrier distance from the start as in section 2
of the linked proof. One may extend the barrier past the rectangle
and take the full horizontal chart in the distance calculation.
The elementary gradient bound and the stopped martingale inequality
give terminal outward tail upper exponent at most $-l^2/2$.
The scalar calibrated terminal exponent is $-r^2/2$, a contradiction.
Approximation from below gives the left side of (1).

## 3. Upper envelope by a controlled crossing

Suppose $|Z_{b_+}(x)|<L(r)$ for $r>0$. Choose $l<r$ with the
same strict inequality at $l$. A monotone crossing path of
length at most $l$ in the upper-barrier metric ends strictly beyond
the level. Choose the excess small so that the path stays inside
the price interval. Parametrize at constant speed on $[0,1]$,
writing $\zeta$ for the physical path. Its velocity is bounded,
and with $C_+$ the upper-barrier covariance,
$$
 \int_0^1\dot\zeta^\top C_+(\zeta)^{-1}\dot\zeta\,ds\le l^2 .
$$
Take a compact neighborhood in the state space with the path
in its interior. On it the actual covariance $C$ satisfies
$C^{-1}\le C_+^{-1}+o(1)\operatorname{Id}$ in quadratic form.
This uses the opposite barrier inequality, uniform ellipticity
on the compact and the vanishing mixed entry.

For horizon $T$ choose the predictable Brownian shift
$\Sigma(t,X_t,Y_t)^{-1}\dot\zeta(t/T)/T$ up to exit from that
neighborhood, where $\Sigma\Sigma^\top=C$ is the actual loading
matrix on independent drivers. Values on exceptional sets can be
clipped to the compact bound without changing time integrals,
by the scalar price densities. This bounded shift at fixed $T$
defines an equivalent law. Under it the stopped rescaled path
has prescribed velocity, an $O(T)$ drift error and martingale
bracket $O(T)$. Hence the exit probability vanishes and the
terminal crossing probability tends to one. The entropy times
$T$ has upper limit at most $l^2/2$ by the inverse covariance
bound, convergence to the path, continuity of $C_+^{-1}$ and
bounded velocities. Binary entropy contraction contradicts the
scalar exponent. This proves the right side of (1) by approximation.
The argument uses no differentiation of $m$.

## 4. A uniquely determined jump for the bump example

If the envelopes agree almost everywhere, (1) is equality for
each interval. Differentiating absolutely continuous primitives
on each ray gives (2). Moreover $H(s)=L(\sqrt s)^2$ is convex
on $0<s<R_*^2$. It is a supremum of affine functions of $s$,
since a path with energy larger than $s$ contributes a negative
value and may be included harmlessly. For a finite factor interval
take paths with energy below $R_*^2$. Hence on every compact
positive radial interval $L'$ has a representative of bounded
variation, given by $r H'_+(r^2)/L(r)$. Formula (2) admits
one-sided limits there, with at most countably many jumps.

For the unit target and $F=1+\psi$ in the linked bump example,
$L(r)=r$ up to $r_c$ while the minimizing bump path gives
$L'_+(r_c)\ge1+J_*>1$. Thus if the essential envelopes agree
almost everywhere, the outward limits of the resulting profile
at either threshold radius $r_c$ satisfy
$$
 M_{\rm inner}=1,\qquad M_{\rm outer}\ge(1+J_*)^2>1 .
$$
These are one-sided limits of the representative, not values
assigned to the conditional expectation at a null price.

The bracket uses a target admitting an initial limit and a
vanishing limiting correlation. For nonzero limiting correlation,
ordering the horizontal variance need not order the full matrices.
Neither agreement of the envelopes nor uniqueness at positive
dates follows here. This argument is analytical without Lean
verification.

[Moving spatial primitives](CORRELATED_PRIMITIVE_TRACE.md) identify a weak trace with nonzero limiting correlation under a chart regularity condition.
