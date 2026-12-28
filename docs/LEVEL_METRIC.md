# Ancient rigidity by cumulative levels

The [logarithmic metric](LOG_LEVEL.md) extends the theorem below to logarithmic contrast less than pi.

For the [frozen problem](BLOW_UP.md), assume $0<a\le V_0\le b$
and $\log(b/a)<2$. Here $a,b$ denote level bounds only.
Every ancient probability kernel solution on the whole price line is
constant almost everywhere. No similarity or initial regularity is needed.
The case of a constant multiplier follows from the heat equation.
Take $a<b$ below.

The [inverse-level approach](UNBOUNDED_LEVEL.md) allows an unbounded range under a reference-law condition.

## Coercivity on the level interval

Write $F(v)=P(V_0\le v)$ and $G(v)=H(V_0\le v)$ for $a<v<b$.
Then $F_s=G_{zz}$ in distributions with values in $E=L^2((a,b),dv)$.
Indeed for each compactly supported time-price test the original equation
annihilates a finite signed factor measure against all smooth compact
functions. It therefore holds for Borel level tests, and Fubini gives
the vector equation. Integration of the indicator functions gives
$$
 M=b-\int_a^b F,\qquad MG(v)=vF(v)-\int_a^v F.
$$
For two probability sections put $d=F_1-F_2$, $e=G_1-G_2$,
$S=\int_a^b d$. Then
$$
 M_1 e(v)=v d(v)-\int_a^v d+S G_2(v).
$$
Thus $\|e\|_E\le K\|d\|_E$ with $K=(b+2(b-a))/a$.
Pair with $d$ and integrate the triangular term exactly to get
$$
 2M_1\langle d,e\rangle
 =2\int_a^b v d^2+ S\int_a^b(2G_2-1)d
 \ge (2-\log(b/a))\int_a^b v d^2 .
$$
Indeed the adverse product is bounded in absolute value by
$(\int |d|)^2\le\log(b/a)\int v d^2$. Hence
$\langle d,e\rangle\ge c\|d\|^2$ with $c=a(2-\log(b/a))/(2b)>0$.
This metric uses the ordered values of the multiplier, even if $V_0$
is nonmonotone as a function of the factor.

## Weak estimates on ancient cylinders

Fix a top time strictly inside the ancient interval and use backward
cylinders $Q_R$ with spatial radius $R$ and duration $R^2$.
All inner products below are in $E$. Use smooth cutoffs $\chi$ equal
to one on $Q_R$, supported spatially and at the lower time inside
$Q_{2R}$, with $|\chi_z|\le C/R$, $|\chi_s|\le C/R^2$.
They need not vanish at the top. Constants below may depend on $a,b$.

For $0<h<R$ set $U=\int_z^{z+h}F(s,r)\,dr$, $D=G(s,z+h)-G(s,z)$.
Then $U_s=D_z$, $U_z=F(s,z+h)-F(s,z)$, $\|U\|\le h\sqrt{b-a}$.
Test against $\chi^2 U$ and discard the nonnegative top term. This gives
$$
 c\iint\chi^2\|U_z\|^2
 \le \iint|\chi\chi_s|\|U\|^2
 +2K\iint|\chi\chi_z|\|U\|\|U_z\|.
$$
The identity before estimation follows by space-time convolution on
a slightly larger interior cylinder and strong local square convergence
of $U,U_z,D$. Drop the top term before passing to the limit.
Absorption gives $\iint_{Q_R}\|U_z/h\|^2\le C R$.
Spatial difference quotients and the Lipschitz bound therefore give
$$
 \iint_{Q_R}(\|F_z\|^2+\|G_z\|^2)\le C R .
$$

Next let $J$ be the backward time average of $G$ over length
$\tau<R^2$ and let $A,B$ be the backward time differences of $F,G$
divided by $\tau$. The equation gives $A=J_{zz}$, while $B=J_s$,
$\langle A,B\rangle\ge c\|A\|^2$ and $\|B\|\le K\|A\|$.
Pair with $\chi^2 B$ and integrate by parts first in space and then
in time, dropping the nonnegative final gradient energy on the left.
For fixed $\tau$, both $J_z$ and $(J_z)_s=B_z$ are locally square
integrable, justifying the time integration. This yields
$$
 c\iint\chi^2\|A\|^2
 \le \iint|\chi\chi_s|\|J_z\|^2+
 2K\iint|\chi\chi_z|\|J_z\|\|A\|.
$$
Absorption and Jensen on $Q_{3R}$ give
$\iint_{Q_R}\|A\|^2\le C/R$.
Let $R$ grow at fixed $\tau$. All positive time differences vanish
in local square norm, so $F$ is time independent. The explicit formula
then makes $G$ time independent and $G_{zz}=0$. Boundedness gives
spatial constancy, and coercivity transfers this to $F$.

## Recovering the full kernel

The result so far identifies a constant $M$. To distinguish factor
values with identical levels, fix $t$ and a smooth compact price test
$\psi$ of integral zero. Evolve it backwards over duration $T$ by
the heat semigroup of diffusivity $V_0(y)/M$ for each factor value
$y$, multiplying by any bounded Borel factor test. This is legitimate
by first replacing the diffusivity in the test by simple functions
uniformly approximating it. For fixed $T$ the residual is bounded by
the uniform error times $T\sqrt{D_+/D_-}\|\psi''\|_1$ times the factor test bound, since each heat kernel
is dominated by that multiple of the kernel at the maximal diffusivity
$D_+$, where $D_-=a/b$, $D_+=b/a$. Spatial cutoffs are removed by
the same domination on derivatives of the test. The pairing identity
holds at almost every pair of endpoints, or using the weakly continuous
versions for the countable simple tests and their limits.

Write $\psi=\Psi'$ with compactly supported $\Psi$. The earlier
endpoint is bounded by $C T^{-1/2}\|\Psi\|_1$ times the factor test
bound, since the supremum of the absolute heat kernel derivatives over
this diffusivity interval has that order in spatial $L^1$ by Gaussian
scaling. Sending $T$ to infinity proves spatial constancy by a countable
determining family. The original equation then gives time constancy.

## Consequence and scope

Under the additional interior compactness and continuity hypotheses
of [the rescaling argument](BLOW_UP.md), if every candidate frozen
multiplier satisfies this contrast bound, the nonconstant limit is
impossible. Thus the scalar averages have vanishing parabolic mean
oscillation there. With the other assumptions of the
[parabolic metric criterion](PARABOLIC_METRIC.md), including localization
of the nonlinear region away from initial time, this supplies its
oscillation input. The contrast restriction is on the reference
multiplier at a frozen time and price across factor values. There is
no new time continuity assumption on the target local variance.

The Lean module LevelMetric checks the integral coercivity estimate
from the triangular identity using $k(v)=v d(v)$ and $d\mu=dv/v$,
and the scalar cutoff absorption. The PDE estimates, limit and recovery
of the kernel are mathematical arguments here. Neither the unbounded
case nor the initial-time rescaling is resolved by this theorem.
