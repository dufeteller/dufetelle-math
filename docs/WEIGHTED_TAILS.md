# A weighted tail comparison without a Fourier expansion of the multiplier

[SymmetricTail.lean](../LSV/Calibration/Comparison/SymmetricTail.lean)
checks the symmetrization and the resulting coercivity for two probability
laws with independently computed denominators. The stochastic application
and path-law argument below are analytical proofs outside Lean.

## A sufficient criterion on the real factor line

Let the price have log drift $-A/2$ and variance $A=aV/M$, with $M$ the
conditional expectation of $V$ given the price. Use (H), a common initial
law with point price, and the same calibrated price marginal as in the
[spectral comparison](SPECTRAL_COMPARISON.md). Let the real factor have
drift $b(t,x,y)$ and variance $d(t)$, bounded above and below by positive
constants. Assume bounded drift uniformly Lipschitz in both spatial variables.
Write $C=\rho\sqrt V$ for the correlation profile times the square root
of the multiplier. As usual $|\rho|<1$.

After a common positive scaling of $V$ depending on time and price,
suppose $v_-\le V\le v_+$ for positive constants. Let $w$ be a fixed
positive smooth probability density on the line such that the first two
derivatives of $\log w$ are bounded. At each time and price assume the
profiles $V,C$ are locally absolutely continuous in $y$, with

$$
|V_y|\le Lw,\qquad |C_y|\le Dw,\qquad |C|\le B.
$$

Use constants $I,R$ bounding respectively $\int w/V$ and $|\rho|$ uniformly.
Set

$$
\ell=LI/2,\qquad
K=R+D\sqrt I+BL\sqrt I/(2v_-).
$$

**Claim.** If $\ell+K^2<1$, any two calibrated weak solutions have the
same path law. The criterion has no spectral assumption on $V$. The
weight and regularity conditions, deterministic factor variance and
strict inequality are additional hypotheses beyond (H), (L), (C).

For example take $F(y)=(1+e^{-y})^{-1}$, $w=F'$, $V=1+\theta F$,
$\theta>0$ constant and $\rho=0$. Then $L=\theta$,
$I=\log(1+\theta)/\theta$ and $K=0$. The criterion allows
$1+\theta<e^2$, including the ratio seven. There is also a nonempty
interval of nonzero constant correlations for every strict ratio in
that range, since $D$ and $B$ can be taken proportional to $|\rho|$.

## Fixed-section estimates

Let $p_i$ denote joint measures at time $t$ disintegrated with respect
to Lebesgue measure in price, so their factor sections have the same mass
$q_t(x)$. The following three tails use the interval $(y,\infty)$:

$$
U=\int (dp_1-dp_2),\quad
J=a\int V(dp_1/M_1-dp_2/M_2),\quad
Z=\sqrt a\int C(dp_1/\sqrt{M_1}-dp_2/\sqrt{M_2}).
$$

The covariance tail is $\sqrt d Z$. Put $\sigma=w\,dy$ and
$E=\int V U^2\,d\sigma$, all at the fixed section.
The difference of the raw moments of $V$ is
$\Delta=\int V_y U\,dy=q_t(x)(M_1-M_2)$.
With $H$ the normalized tilted upper tail of the second law, integration
of the primitive gives

$$
J(y)=\frac{a}{M_1}
\left[V(y)U(y)+\int(\mathbf1_{y<z}-H(y))V_y(z)U(z)\,dz\right].
$$

For $y<z$ the two exchanged kernels, with slopes $G=V_y/w$, add to
$(1-H(y))G(z)-H(z)G(y)$. Their sum has modulus at most $L$ because
$H(z)\le H(y)$. The diagonal is null for $\sigma\otimes\sigma$, regardless
of atoms of the original laws. Thus the loss in the pairing is bounded by
$(L/2)(\int |U|\,d\sigma)^2\le\ell E$. In particular

$$
\int UJ\,d\sigma\ge (a/M_1)(1-\ell)E.
$$

For $Z$, the raw difference is $C(y)U(y)+\int_y^\infty C_y U$.
Its norm in $L^2(\sigma)$ is at most $(R+D\sqrt I)\sqrt E$.
After factoring out $\sqrt{a/M_1}$, the remaining correction has
absolute value at most
$Bq_t(x)|1-\sqrt{M_1/M_2}|\le B|\Delta|/(2v_-)$.
This yields $\int Z^2\,d\sigma\le(a/M_1)K^2 E$.

## Weak energy argument

Write $h=\sqrt w$, $l=h'/h$ and multiply each of $U,J,Z$ by
$e^{x/2}h$, denoting the results by $u,j,z$. They are square integrable
in space-time by the scalar bound $\int e^x q_t(x)^2\,dx\le C/\sqrt t$.
Set $P=-\partial_{xx}+1/4$, $D_x=\partial_x-1/2$. Integrating the
forward equation in the factor gives the following distributional identity:

$$
2u_t=-Pj+d u_{yy}+2\sqrt d D_x\partial_y z+
\partial_y F_1+F_0-2\sqrt d D_x(lz),
$$

$$
F_1=-2(dl+b)u,\qquad
F_0=[d(l^2+l')+2b_y+2bl]u.
$$

In fact the tail drift before conjugation is $-bU_y$ and the mixed term
is $\sqrt d\,\partial_x\partial_y Z$ in the equation for $U_t$.
One obtains the identity by testing the weak law against primitives of
compactly supported tests in $y$. These primitives are bounded and
constant at each end. Cutoffs tend to one by finite mass and bounded
coefficients. The zero initial trace holds in distributions for the
difference. Multiplication by $e^{x/2}h$ preserves this assertion for
compactly supported tests. All terms belong to distributions of at most
polynomial growth in space after this transformation by the stated
space-time bounds.

Test by $P^{-1}u$. Write $A_0=\|P^{-1/2}u\|_2$,
$A_1=\|P^{-1/2}u_y\|_2$ for the spatial norms. The operator
$D_xP^{-1/2}$ has norm one and $\|P^{-1/2}\|\le2$.
The principal mixed term therefore costs at most
$2\sqrt d\,A_1\|z\|_2$. The terms with $F_0,lz$ cost at most
$C_0 A_0(\|u\|_2+\|z\|_2)$.

For the drift term in $F_1$, using just its $L^2$ norm could consume
the whole reserve. Use the bound for multiplication by $b$ in the price norm
$\|P^{-1/2}\cdot\|_2$. The uniform spatial Lipschitz assumption gives it
by duality with the $H^1$ norm in price. Then
$\|P^{-1/2}F_1\|_2\le C_1 A_0$ and its cost is at most $C_1 A_0 A_1$.

To justify the test, first project the equation onto spatial Fourier
frequencies $|\xi|,|\zeta|\le n$. All projected derivatives are bounded
operators on the projected $L^2$ space. The projected solution is
absolutely continuous in time with zero initial value. Indeed testing
the original equation up to the initial time extends from compact tests
to Schwartz tests by cutoff and the $L^2$ bounds, then to the projected
space by approximation in spatial $H^2$. The projected pairing is an
ordinary Hilbert space identity. Young's inequality absorbs one half
of the projected $d A_1^2$ using the unprojected square-integrable
sources $F_1,z$. The price pairing is bounded in time integral by
$\|u\|_{L^2_{t,x,y}}\|j\|_{L^2_{t,x,y}}$. This proves a uniform time
integral bound for the projected $A_1^2$. Monotone convergence and
Plancherel give $P^{-1/2}u_y\in L^2$. Pass to the limit in the integrated
identity by strong convergence of the projections, including at almost
every terminal time. The sharper bounds above now apply to the original
products.

Put $E_0=\int e^x(a/M_1)E\,dx$. The section bounds give
$\|z\|_2^2\le K^2 E_0$ and $\|u\|_2^2\le C E_0$.
Choose $0<\tau<1$ with $K^2/\tau<1-\ell$.
The principal mixed term costs at most
$\tau d A_1^2+K^2 E_0/\tau$. Absorb $C_1A_0A_1$ and the remaining
lower-order terms into the strict reserves by Young's inequality.
For almost every terminal time $t$ this yields

$$
A_0(t)^2+c\int_0^t(E_0+dA_1^2)\,ds\le C\int_0^t A_0^2\,ds
$$

for some $c>0$. Hence $U=0$ almost everywhere. Right continuity of
the tails identifies the sections, then weak continuity identifies
all one-time laws.

## From dates to paths

Once the common moment is fixed, compare measures weighted by the
same past cylinder indicator as in the
[spectral proof](SPECTRAL_COMPARISON.md). Their price marginals may now
differ. The formulas for $J$ and $Z$ use the fixed denominator, so
$H=0$ and the square-root correction vanishes. The symmetrized estimate
still applies with the same $L$. The bounded upper tails remain square
integrable after multiplication by $h$, even when the lower endpoints
have different masses. The argument restarts from zero weighted
difference at the last observation date. Induction on dates identifies
the path laws.
