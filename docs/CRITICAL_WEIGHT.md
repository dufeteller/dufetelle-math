# Direct comparison with an unbounded price multiplier on an active region

This is a conditional uniqueness theorem for the calibrated equation
itself. It uses the [signed logarithmic calculation](SIGNED_TAIL.md),
without an ancient-limit argument. There is also a separate unconditional
**linear** comparison once the joint marginals have been identified.

The [moving price weight](MOVING_PRICE_WEIGHT.md) allows a globally unbounded conditional mean under a rescaled shape test.

## Statement and limitations

Keep (H) and the price atom. Use zero covariance. On the positive
half-line let the autonomous factor have variance $d(t,y)=g(t)y$,
with $g$ bounded and bounded below by a positive constant, and drift
$b(t,y)=m(t)+b_1(t,y)$ with $m$ bounded, $2m-g\ge c>0$,
$b_1(t,0)=0$ and $b_1$ uniformly Lipschitz in $y$. Time dependence
can be measurable. Take the same initial law. Assume for the two
solutions, for some $p>1$,
$$
 \sup_{0<t\le T} E[Y_t^{-p}+Y_t^2]<\infty .
$$
For example this holds for a CIR factor from $y_0>0$ when
$\nu=2m/g>1$ and $1<p<\nu$. Indeed for drift $m-\kappa y$,
$\kappa>0$, its Laplace transform is
$(1+c_t u)^{-\nu}\exp(-y_0 e^{-\kappa t}u/(1+c_t u))$
with $c_t=g(1-e^{-\kappa t})/(2\kappa)$, as follows by Ito's formula
on the bounded backward exponential-affine solution. Integrate against
$u^{p-1}/\Gamma(p)$, splitting at $1/c_t$. The first part is bounded
by exponential decay in $u$ and the second by
$C c_t^{-p}\exp(-c'/c_t)$. The second moment follows by localization.

After common scaling let $V(t,x,y)=y$ on a Borel time-price set
$\mathcal A$, and $V=1$ elsewhere. A fixed rescaling of the factor
units is allowed with correspondingly transformed coefficients.
On $\mathcal A$ assume for **one** solution, almost everywhere under
$q(t,x)\,dt\,dx$, that the conditional law $P$ of $Y$ given price
has CDF $F_P$, mean $M$, and satisfies
$$
 \int_0^1 F_P(v)^2\,dv/v+
 \int_1^\infty \left(\int_{(v,\infty)} y\,dP(y)\right)^2\,dv/v
 \le (E_P\max(1,Y))^2. \tag{S}
$$
Then the two joint laws coincide at all times and their path laws
coincide. Independently of (S), if the joint marginals already agree,
the path-law conclusion holds even for $\mathcal A$ the whole plane.

Condition (S) is substantive. For $M>2$, on $1<v<M/2$ the inner tail
moment is at least $M/2$, so $\log(M/2)\le4(1+1/M)^2$.
Thus (S) bounds $M$ on the active region. It cannot cover the global
case of the [moment obstruction](MOMENT_OBSTRUCTION.md) when its
hypotheses apply. No existence of a reference satisfying (S) is
asserted. A discontinuous activation may also fall outside the
regularity hypotheses of the existence article. The result is a
comparison given solutions, not the general HLC theorem.

## Price conjugation

Use $F$ for the cumulative signed factor difference per unit price,
and $J$ for the corresponding cumulative price variance flux as in
[direct comparison](POINT_CUMULATIVE.md). Write
$U=(\partial_x+1)^{-1}F$. Autonomy and zero covariance give exactly
$$
 2 U_t=\partial_x J+\partial_y(gy U_y)-2b U_y .
$$
The initial trace is zero at the comparison date. Testing with
$e^x w(y)U$ gives price contribution $-\int e^x w FJ$ since
$U_x+U=F$. For nonlinear comparison take $w=y^{-2}$ below one
and $w=1$ above. Off the active region $J=a F$.
On it the signed calculation in the preceding note at the **endpoint**
$\lambda=2,q_{\rm exponent}=0$ gives $\int w FJ\,dy\ge0$.
Indeed its squared functional norm $B$ satisfies $B+2a_0^2\le
(1+a_0)^2$ with $a_0=E_P(1-Y)_+/M$ by (S). Complete the trace
square and use $X+ST+B S^2/4\ge0$ in that note's notation.
The positive scalar factors from the price density and target do
not affect the sign. Conditional inverse and second moments are finite
almost everywhere, so the endpoint identities apply by the tail bounds
there. There is no need to perturb exponents or control the size of
the price derivative by a strict gap.

## Factor calculation and endpoints

Set $Z=\sqrt w U$. Below one the weak factor integrand after testing is
$$
 -gy U_y(wU)_y-2bU_y wU
 =-gy Z_y^2+(g-2b)Z^2/y-2bZZ_y .
$$
Above one it is $-gyZ_y^2-2bZZ_y$. The traces of $Z$ match at one.
Integration of the last term therefore gives $b_y Z^2$ without an
interface contribution. The resulting bound is
$$
 -gy Z_y^2-c1_{y<1} Z^2/y+C Z^2
$$
in the integral, because $|b_1|\le C y$. For clarity the endpoint
justification follows.

The common scalar target density satisfies
$\|e^x q_t\|_\infty\le C_T t^{-1/2}$ by the standard Gaussian upper
bound for the scalar divergence equation
$2q_t^{\,\prime}=\partial_x(a q_x+(a_x+a)q)$, where the prime denotes
the time derivative. The drift in divergence form is bounded by (H).
All exponential price moments on the horizon are bounded as well.
These marginal estimates also apply by domination when comparing
weighted laws.

For either sign of the difference, $|J|\le Cq$. Near zero the price
integral of $|F|$ is at most $C y^p$. Above one it is at most
$C y^{-2}$ for the nonlinear difference by cancellation of total mass.
Thus $\int e^x w |FJ|$ is integrable in space-time, and the same holds
for $e^x w F^2$. The weighted price resolvent acts by an integrable
exponential kernel after multiplication by $e^{x/2}$. More precisely
Young's inequality from measures to $L^2_x$ gives
$$
 \int e^x U^2 dx\le C\left(\int e^{x/2}|F|\,dx\right)^2 .
$$
Holder with the uniform exponential moments yields a bound $C y^{2p'}$
near zero for some $1<p'<p$ and $C y^{-d}$ at infinity for some
$d>1$. In particular the price integral of $e^x Z^2$ is $o(1)$ at
zero and integrable at infinity.

To justify the local energy identity, on every compact subinterval
of positive factor values the marginal factor density is space-time
square integrable. Use the independent-copy occupation argument of
the direct note restricted to that subinterval, where the sum of
bracket rates is bounded below. For instance restrict both copies
to the subinterval before averaging a mollifier of their difference.
This bounds the integrated squared mollifications of the restricted
law. The expected local time bound follows from the drift and moment
bounds, using positive starting times if needed. Disintegrating gives
$U_y$ locally square integrable as in that argument. Localize also in
price, apply the Sobolev energy identity and pass to the price limit
first. More explicitly use squared price cutoffs with bounded first
derivatives and compact factor cutoff $\chi^2$. The extra price term
is bounded by the tail integral of $C e^x w |UJ|$, finite on the
factor strip by the price square bounds. Absorb the mixed cutoff
product from the factor diffusion into half the negative gradient
term before removing the price cutoff. This leaves only
$$
 C\int e^x [y|\chi'|^2+(1+y)|\chi\chi'|]Z^2 .
$$
Here the derivative falling on $\sqrt w$ contributes at most
$C|\chi\chi'|Z^2$ near zero. No global derivative integrability was
assumed. Take transitions on $[h,2h]$ and $[N,2N]$ with slopes
$O(1/h)$ and $O(1/N)$. The last display tends to zero by the bounds
on $Z^2$. The local zero trace follows from the weak equation including
the comparison date, or by testing the adjoint primitive against the
equal initial measures. Dropping nonnegative costs and using the
price sign now gives $\|Z(t)\|_{L^2(e^x)}^2\le C\int_0^t
\|Z(s)\|_{L^2(e^x)}^2 ds$ almost everywhere. Gronwall and weak
continuity identify every joint marginal.

## From joint marginals to paths without the tail test

Restart with the common denominator and bounded nonnegative weights
on past cylinders as in the direct note. The signed mass at fixed price
need not vanish. Use $w=y^{-2}$ on the **whole** half-line. The factor
calculation now has the potential $(g-2b)/y$ everywhere, still bounded
above. At infinity $|F|\le Cq$ suffices for all cutoff and integrability
bounds because of the weight. The lower endpoint bounds persist by
domination. On the active set the flux up to the factor $a/M$ is
$yF-\int_0^y F$. Put $z=\log y$ and $j(z)=y^{-1}\int_0^y F$.
Then $F=j+j'$ and the price pairing without $a/M$ equals
$$
 \int_{\mathbb R}(j+j')j'\,dz
 =\int_{\mathbb R}|j'|^2\,dz+\tfrac12 F(\infty)^2\ge0.
$$
Indeed $j(-\infty)=0$, $j(+\infty)=F(\infty)$ by averaging, and
the conditional moments give integrability at both ends. This proves
the linear comparison at each restart. Cylinder induction and
continuity identify the path laws. This last step by itself does
not prove joint marginal uniqueness.

CriticalWeight contains algebraic identities for the two conjugations,
the inward drift and the linear mass term. The stochastic estimates,
boundary passage, nonlinear comparison and induction are analytical.
