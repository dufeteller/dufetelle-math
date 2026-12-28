# Small mean oscillation at one scale for the frozen equation

[Weak limits of the scalar mean](SCALAR_DILATION.md) provide a sufficient test for reaching the threshold.

## Statement

Let $P_s=H_{xx}$, $H=VP/\int VdP$, on a backward cylinder,
with a fixed Borel multiplier $0<a\le V\le b<\infty$.
Write $F,G$ for the CDFs of the level $V$ under $P,H$, in
$E=L^2((a,b),dv)$. Suppose $a<b$. For $Q_r=(-r^2,0)\times(-r,r)$
or any translate define
$$
 e(r)^2=\fint_{Q_r}\|F-(F)_{Q_r}\|_E^2.
$$
There exist $\epsilon>0$ and $0<\theta<1/8$ depending only on
$a,b$ such that $e(r)\le\epsilon$ implies
$e(\theta r)\le e(r)/2$. The only solution assumption is the
distributional equation against bounded factor tests, equivalently
for this argument the CDF equation $F_s=G_{xx}$.

Consequently any ancient solution with $\liminf_{R\to\infty} e(R)
<\epsilon$ at a fixed top point is constant on its past half-plane.
For rigidity on the entire ancient domain one may take the top at
the end of the domain. This needs neither a prescribed rate nor a
density or entropy bound. In particular it applies if the mean
relative entropy of $P$ to any cylinder-dependent constant law tends
to zero on a sequence of expanding cylinders, by Pinsker. It does
not prove the smallness condition for all ancient solutions.

## A metric for each constant comparison

Let $K$ be the set of level CDFs in $E$. It is compact by monotonicity,
boundedness and subsequence convergence at continuity points. Endpoint
atoms are allowed. It is convex and closed under probability averages.
For $C\in K$ let $J$ be its tilted CDF, $m_C=b-\int C$.
The [level identity](LEVEL_METRIC.md) is exactly
$$
 G-J=A_J(F-C)/m_F,\qquad
 A_J f(v)=v f(v)-\int_a^v f+J(v)\int_a^b f .
$$
Unlike a difference of two moving sections, the entire operator
apart from the scalar denominator is fixed when $C$ is fixed.

The spectrum of $A_J$ on the complexified space is contained in
$[a,b]$. For $\lambda$ outside this segment solve
$(A_J-\lambda)f=g$ by setting $u(v)=\int_a^v f$, $S=u(b)$.
Then
$$
 (u/(v-\lambda))'=(g-J S)/(v-\lambda)^2,\quad
 S\left(\frac1{b-\lambda}+\int_a^b\frac{J(v)}{(v-\lambda)^2}dv\right)
 =\int_a^b\frac{g(v)}{(v-\lambda)^2}dv .
$$
The bracket is $\int_{[a,b]}(v-\lambda)^{-1}dJ(v)$ by Fubini,
nonzero by its imaginary part or constant real sign. These formulas
give a bounded inverse by integration followed by differentiation.
The operators vary norm continuously over a compact family. A fixed
rectangular contour enclosing the segment inside $\Re\lambda>a/2$
therefore gives uniform $\|\exp(-t A_J)\|\le C_0 e^{-at/2}$
by holomorphic functional calculus. Thus
$$
 B_J=\int_0^\infty e^{-t A_J^*}e^{-t A_J}dt,\qquad
 A_J^*B_J+B_J A_J=I .
$$
The metrics are uniformly equivalent to the original norm (use
uniform continuity at time zero for the lower bound). In particular
$\langle B_J(F-C),G-J\rangle=\|F-C\|^2/(2m_F)$ in real space.
No single metric is required to work for every reference.

## Primitive and affine estimate

Work at unit scale. There is an $E$-valued primitive $U_x=F$,
$U_s=G_x$. To construct it, center a spatial primitive to have
zero average against a fixed smooth unit-mass bump $\varphi$
supported inside the interval. Its time derivative is
$G_x+\int \varphi' G$ by the equation. Subtract the time primitive
of the last term. The same construction for $F-C,G-J$ shows that
after subtracting $Cx$ and a constant, the $L^2(Q_1)$ norm is at
most $C_0\|F-C\|_{L^2(Q_1)}$ by the uniform Lipschitz bound on
the tilt. Any two primitives differ by a constant.

For **every** $C\in K$ and intercept $d\in E$,
$$
 \int_{Q_{r/2}}\|F-C\|^2
 \le C_0 r^{-2}\int_{Q_r}\|U-Cx-d\|^2 .
$$
Indeed test $(U-Cx-d)_s=(G-J)_x$ by a squared cutoff times
$B_J(U-Cx-d)$. Drop the nonnegative top term. The spatial cutoff
error is absorbed by the exact metric identity and the Lipschitz
bound. The time cutoff costs $C_0/r^2$. The Hilbert energy test
is legitimate locally since the primitive has spatial derivative
in $L^2$ and time derivative in the spatial dual first-order space.
All constants are uniform in the affine comparison.

## Improvement without compactness of the Hilbert unit ball

Let $C=(F)_{Q_1}$, $e=e(1)>0$ and normalize
$W=(U-Cx-d)/e$ with the intercept just constructed. Then
$$
 \|W\|_2+\|W_x\|_2+\|D\|_2\le C_0,\qquad
 W_s=D_x,\qquad D=(G-J)/e=L W_x+R,\qquad L=A_J/m_C .
$$
Here $\|R\|_{L^1(Q_1;E)}\le C_0 e$, by the exact secant formula,
$|m_F-m_C|\le\sqrt{b-a}\|F-C\|$ and the squared excess.
Use a nonnegative smooth unit-mass parabolic mollifier of radius
$\delta<1/16$ sampling only the past (time lags between
$\delta^2/2$ and $\delta^2$). On $Q_{3/4}$ the smoothed $W_\delta$
has bounded $L^2$ norm and
$$
 \|W_\delta-W\|_2\le C_0\delta,\qquad
 (\partial_s-L\partial_{xx}) W_\delta=\partial_x R_\delta .
$$
For the approximation, spatial smoothing costs $C\delta$ by the
gradient bound. Its time derivative after spatial smoothing is
bounded in $L^2$ by $C/\delta$ using $D_x$, so time smoothing costs
another $C\delta$. Use a product mollifier. Every fixed derivative
of the forcing is bounded by $C_\delta e$ by the $L^1$ estimate.

Uniformly on $Q_{1/4}$ including the top limit,
$$
 \|(W_\delta)_{xx}\|_\infty+\|(W_\delta)_s\|_\infty
 \le C_1+C_\delta e .
$$
For detail, on nested cylinders test the constant-coefficient
equation and its first four spatial derivatives against the
corresponding derivative times $B_J$ and a squared cutoff.
By $\langle B_J v,Lv\rangle=\|v\|^2/(2m_C)$, each step bounds
the next spatial derivative in space-time $L^2$ and the current
one in $L^\infty_s L^2_x$ by the previous space-time norm and the
corresponding derivative of the forcing. Spatial one-dimensional
Sobolev embedding on the second derivative and the equation give
the display. This proof has no dependence on the dimension of $E$.

For $r<1/4$ use the affine spatial Taylor polynomial of $W_\delta$
at the top center. Its slope $p$ satisfies $C+ep\in K$ since it
is precisely the mollified $F$ there. The error in $L^2(Q_r)$
for $W$ is at most $C_0\delta+C_2 r^{7/2}(1+C_\delta e)$.
Apply the affine estimate to the original primitive using this
admissible slope and the corresponding intercept. Minimization
over constants in the definition of excess yields
$$
 e(r/2)/e\le C_3[\delta r^{-5/2}+r(1+C_\delta e)].
$$
First choose $r$ small, then $\delta$ small, then $\epsilon$ small
so the right side is at most $1/2$. Take $\theta=r/2$.
The zero-excess case is immediate, and scaling proves the assertion.

## Ancient consequence and limitation

Iterate from arbitrarily large good cylinders until the radius lies
between a fixed radius $r_0$ and $r_0/\theta$. The number of steps
diverges. Restriction to $Q_{r_0}$ costs at most $\theta^{-3/2}$
in excess. Thus $F$ is constant on every such cylinder. Its mean
is fixed, so the full probability kernel is constant by the
constant-mean heat argument of the level note. This excludes
nonconstant ancient solutions with even a single sequence of scales
below a fixed oscillation threshold. A hypothetical remaining
solution must have a positive oscillation floor at all large scales.
This statement concerns the frozen equation only. In particular
it does not handle the initial price atom or unbounded multipliers.
