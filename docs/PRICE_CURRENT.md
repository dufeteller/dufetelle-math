# Conditional comparison by subtracting the marginal price current

This is an analytical argument. Only some algebra is supplied in Lean.

An [integrated current estimate](RESIDUAL_CURRENT.md) is available under label regularity.

## Statement and additional assumptions

Keep (H) and the point price. Take a real factor with zero correlation,
bounded drift $b$ and bounded uniformly positive variance $d$, both
measurable in time and uniformly spatially Lipschitz. Take $V=v(y)$
in $C_b^2$ bounded away from zero (a common positive multiplier depending
on time and price cancels). Allow arbitrary contrast and a common initial
factor distribution $\sum_i \pi_i\delta_{y_i}$ with finitely many distinct
sites and positive masses. Write $p,r$ for two calibrated joint densities,
$q$ for their common price marginal and $m,n$ for their respective
conditional means of $v$.

Assume the following additional regularity and bounds.

* On every strip $[\delta,T]$ both densities are positive, locally
  absolutely continuous in time and spatially $C^2$, with logarithms,
  their time derivatives and their first two spatial derivatives of
  the logarithms bounded by polynomials in the space variables uniformly
  on the strip. Assume $m,n$ locally uniformly Lipschitz in price there
  with polynomially bounded spatial derivatives. The equations may be
  distributional. These strong assumptions suffice for the tests below.
* Near zero assume
  $r\ge c t^{-1}\exp[-C(1+((x-x_0)^2+\min_i|y-y_i|^2)/t)]$.
* Put $h=vp/m,\ k=vr/n$, $\beta=(aq)_x/q+a$ and
  $s=((ak)_x+ak-\beta r)/k$. Require
  $$
  S^2+|\beta|S\le A(t)(1+|x-x_0|^2/t),\qquad
  S^2=q^{-1}\int(h+k)s^2dy,\quad A\ge0,\quad A\in L^1(0,T).
  $$
  This is a pair condition. Replacing $S$ by $\sqrt2\sup_y|s|$
  gives a sufficient reference-only bound.

Then the two **path laws coincide**. The current condition is substantive.
For motivation, in a driftless exactly self-similar frozen price equation
each label's flux derivative equals the label density times the common
velocity $-x/t$ in centered coordinates with unit target. This follows
by integrating the similarity equation once with zero current at infinity.
It does not give the quantitative bound above for the unfrozen problem.

## Joint initial trace independently of the current bound

Use [the central estimate](CENTRAL_FISHER.md) for each law. The strip
assumptions give its Fisher hypothesis by bounded-coefficient Gaussian
tail probabilities. Use the clock $u=\int_0^t a(l,x_0)dl/(2\epsilon^2)$
and coordinates $z=(x-x_0)/\epsilon,\ w=(y-y_i)/\epsilon$ for label $i$.
The central estimate gives a common limiting mean $M_*(u,z)$ in local
measure away from zero and a uniform local space-time Fisher bound in
these coordinates. The clock change has uniformly comparable Jacobian
to the one in that estimate.

Here are details on retaining the microscopic factor coordinate.
In each chart the full scaled densities are precompact in local
space-time $L^1$ away from time zero. Their spatial gradients are
locally bounded in $L^1$ by Fisher and mass. Spatial smoothing at
radius $\eta$ thus costs $O(\eta)$ on smaller cylinders, and the time
derivative after smoothing has integrated norm $O(\eta^{-2})$ by the
forward equation with bounded flux coefficients. Translation compactness
applies. Restrict each law to the initial event $Y_0=y_i$, retaining
its mass. Other labels vanish in this chart on compact sets by bounded
martingale variance rates and bounded drift. The restricted laws are
tight globally in the chart on bounded clocks by the same increment
bounds (fourth moments of increments are $O(|u-u'|^2)$). Thus along a
common subsequence each restricted density converges strongly in
space-time $L^1$ on every compact positive clock interval over the
whole plane, with weakly continuous limiting marginals starting at
$\pi_i\delta_{(0,0)}$ by process tightness.

Extract common weak-star limits $D_i(u)$ of
$d(t(u),x_0,y_i)/a(t(u),x_0)$. The limiting equations are
$$
 \partial_u P_i=\partial_{zz}((v(y_i)/M_*)P_i)+D_i\partial_{ww}P_i.
$$
Indeed the drift vanishes, spatial freezing errors vanish locally,
and strong density convergence permits multiplication by the bounded
coefficients converging in measure or weak-star in time as appropriate.
Conditioning on the initial event preserves the original denominator.

For uniqueness take the difference, Fourier transform in $w$ at $\xi$
and multiply by $\exp(\xi^2\int_0^u D_i)$. Cutoffs justify the Fourier
test by finite mass. The resulting signed real and imaginary parts $g$
solve $g_u=(Bg)_{zz}$ with $B=v(y_i)/M_*$ and zero initial trace.
They are dominated on bounded clocks by a constant times the centered
heat kernel, since each label is dominated in price by the total price
law. Their mass is zero by spatial cutoffs. Hence $U=\int_{-\infty}^z g$
has squared spatial norm $O(\sqrt u)$ by Gaussian tails and satisfies
$U_u=(BU_z)_z$. The integration constant vanishes by testing against
translated compact tests at minus infinity. On positive strips $U$
lies in $L^2(H^1)$ with derivative in $L^2(H^{-1})$. Testing by $U$
gives nonincreasing squared norm, hence zero. Fourier uniqueness gives
the same two-dimensional limit for both laws.

Summing the translated label differences now gives convergence to zero
in $L^1$ of the full scaled difference on $1<u<2$ along every sequence
by subsequence extraction. In the common chart $w=y/\epsilon$ denote
scaled densities by $P,R$. There is a uniform bound on
$\int P|\log(P/R)|^2$ over this slab. For the positive part insert the
mixture weight of the central estimate. Its first log term is controlled
there, and the positive log of the weight over $R$ is bounded by a
constant times one plus the squared distance to the nearest scaled
initial site including price, by the assumed lower bound. Fourth
moments relative to the actual starting label are uniformly bounded.
For the negative part use boundedness of $x\log^2 x$ on $(0,1]$.
Truncating at log magnitude $K$ costs $O(1/K)$ in absolute first
moment, and on the remainder $P|\log(P/R)|\le C_K|P-R|$.

Put $\lambda=m/n$, $\ell=\log(h/k)$ and
$E=\iint vp\ell$. Since $q|\log\lambda|\le C\int|p-r|dy$,
the preceding estimates imply $\liminf_{t\downarrow0}E(t)=0$.
Nonnegativity follows sectionwise from
$\int vp\ell\,dy=mqF$, with $F$ the relative entropy of $h/q$
against $k/q$.

## Entropy production

Write $f=p/r$, $\Delta=\lambda-1$. The first variations of $E$
are $v\ell$ and $-v(f-\lambda)$. Use
$2p_t=((ah)_x+ah)_x+L^*p$, $L=d\partial_{yy}+2b\partial_y$,
and similarly for $r$. All integrations by parts can first use compact
cutoffs on positive strips. In products involving $f$ the factor $r$
cancels the denominator, leaving polynomial factors against $p,r$.
The common transport can also be cancelled before taking cutoffs.
In particular no second derivative of the target is needed.

The factor contribution to $2E'$ is
$$
 \iint r(Lv)(f\log(f/\lambda)-f+\lambda)-\iint dvp|\ell_y|^2
 \le C E-\iint dvp|\ell_y|^2 .
$$
Indeed $f_y=f\ell_y$ cancels the mixed terms and the nonnegative
bracket integrates against $rv$ to $E$.

Set $J_p=(ah)_x+ah-\beta p$, $J_r=ks$. Both integrate to zero
in the factor variable. The transport cancels since
$\int v(p\ell_x-r(f-\lambda)_x)dy=0$. Define
$D=\ell_x-\beta n\Delta/(av)$. Then $J_p=h(aD+s)$.
Below all integrals are in the factor at fixed price and time.
The price contribution per section is
$$
\begin{aligned}
 -\int v\ell_x J_p+\int v(f-\lambda)_xJ_r
 &= -\int vh\ell_x(aD-\Delta s)+\lambda_x\int v(h-k)s\\
 &= -a\int vhD^2+\frac{\beta n\Delta}{a}\int(h-k)s
 +\Delta\int vhDs+\frac{\beta n\Delta^2}{a}\int hs
 +\lambda_x\int v(h-k)s .
\end{aligned}
$$
This uses $a\int hD=-\int hs$ and $\int ks=0$ before estimation.

Let $B_0=\min(1,\sqrt F)$ and $X^2=\int hD^2/q$.
The Hellinger distances of both normalized pairs $(h,k)$ and $(p,r)$
are at most $CB_0$ by the entropy bound and bounded inverse tilt
(normalize the square roots after multiplication by $v^{-1/2}$).
Thus $|\Delta|\le CB_0$ and integrals of either difference against
$s$ or $vs$ are bounded by $CqB_0 S$ by factoring the difference
of squares. Also
$$
 q\lambda_x/\lambda=-\int p\ell_x-\int(p-r)(\log r)_x .
$$
Here $(\log r)_x=s/a+\beta n/(av)+n_x/n-a_x/a-1$.
The terms independent of the factor drop out, giving
$|\lambda_x|\le C(X+|\beta|B_0+B_0 S)$.
Young's inequality therefore bounds the section by
$-cqX^2+Cq B_0^2(S^2+|\beta|S)$.

Finally $\int q B_0^2dx\le CE$ and $B_0^2\le1$.
For $Z=(x-x_0)/\sqrt t$ bounded price drift and variance give
$\int_{Z^2>K}qZ^2dx\le C e^{-cK}$ uniformly up to $T$.
Splitting at $K=c^{-1}\log_+(1/E)$ for positive $E$ gives
$$
 2E'\le C(1+A(t))E(1+\log_+(1/E)).
$$
The right side extends by zero. The reciprocal of the energy modulus
has divergent integral at zero. Integrating from the sequence of
small trace times (or first adding a positive constant to the energy)
gives $E=0$ by Osgood. Equality of tilted laws implies equality of
the original laws by inverse tilt, at every positive date by continuity.

## Trajectories

The now common mean can be taken from the reference, since modifications
on time-price null sets have zero occupation by calibration. On every
positive strip the resulting fixed coefficients are bounded and locally
uniformly spatially Lipschitz. Stopped SDE uniqueness and nonexplosion
give equality of path laws on that strip from equality of its initial
marginals. Exhaustion and continuity include time zero.

Neither the lower bound nor the current estimate nor the strip
regularity has been proved here under (H), (L), (C).
