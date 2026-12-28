# An adjoint correction for scalar curvature with one spatial derivative

## Result

Assume (H) and suppose additionally that $a_x$ has a uniform
spatial modulus $\omega$ satisfying
$$
 \int_0^1 (1+|\log r|)^2\omega(r)\,\frac{dr}{r}<\infty .
 \tag{1}
$$
In particular uniform spatial $C^{1,\alpha}$ for any $\alpha>0$
suffices. Time dependence can be merely measurable. For small
times one has a decomposition of $F=1+(\log(aq))_x$ with
$$
 F=G+J,\qquad |J|\le C,\qquad
 G_x\ge -(1-\theta)G^2-C/t
 \tag{2}
$$
in space distributions for a fixed $\theta\in(0,1)$.
There is no second spatial derivative assumption and no claim
of a pointwise lower bound for $q_t$.

Consequently [weak spatial cancellation](WEAK_PRICE_TEST.md)
applies under its remaining bounded joint model, strip, trace
and score hypotheses. In using that note the polynomial growth
condition on $G$ can be replaced by integrability of $qG^2$
on strips, as detailed below. This gives conditional one-time
and trajectory uniqueness. The spatial modulus (1) is still
extra under (H).

## Three auxiliary densities

All estimates are first proved for smooth periodic coefficients
on circles of length at least four, with constants independent
of smoothness beyond (1), time derivatives and period. We use
the following elementary smoothing fact for the divergence equation
$$
 f_t=(A f_x+B f)_x,\qquad f(0,x)=1 .
$$
For uniformly elliptic bounded Lipschitz $A$ in space and
bounded $B$ with Dini spatial modulus $\nu$, on a short uniform
interval one has $1/2\le f\le2$ and $|f_x|\le C$. Moreover a
modulus for $f_x$ at distance $h<1/2$ is bounded by
$$
 C\left(\sqrt h+h|\log h|+
 \int_0^h(\sqrt r+\nu(\sqrt r))\,\frac{dr}{r}\right).
 \tag{3}
$$
Thus one logarithmic weight in a Dini integral suffices to
retain a Dini modulus after one application.

For detail, extend periodically to the line. Freeze $A$ at a
fixed spatial point $x$ and use the Gaussian propagator with
variance $2\int_s^t A(v,x)\,dv$. The source is the divergence
of $(A(s,y)-A(s,x))f_y+B(s,y)f$. For the value of $f-1$
the first kernel derivative costs at most $C\sqrt T M$ over
a time interval of length $T$, where
$M=\sup(|f|+|f_x|)$. For the gradient differentiate in the
evaluation variable before evaluating at the frozen point.
The second kernel derivative has zero integral and the source
inside the divergence differs from its value at $x$ by at
most $CM(|y-x|+\nu(|y-x|))$. Thus the gradient costs
$CM\int_0^T(\sqrt r+\nu(\sqrt r))\,dr/r$.
Subdivision into segments of length $\sqrt r$ justifies this
bound for the actual supremum modulus. Take $T$ small to
absorb both costs and then to have $|f-1|\le1/2$.
For (3) compare the two frozen formulas. Elapsed times below
$h$ give the displayed integral. On elapsed times $r\ge h$
the unsubtracted sources differ by $O(h)$ from the change of
frozen point, while the second kernel derivatives differ in
$L^1$ by $C(h r^{-3/2}+h/r)$ from the center and variance
changes. Integration gives (3). The logarithmic weight assertion
follows by Fubini, also with one extra logarithm on both sides.

Put $A=a/2$. Reset the following constructions at the left
endpoint of a slab $[s/2,2s]$ for sufficiently small $s$.

1. Let $m$ solve $m_t=(A m_x+(A_x+A)m)_x$ from one. The
   first application of (3) bounds $m_x$ with one logarithmic
   Dini weight remaining. The ratio $v=q/m$ solves
   $v_t=A v_{xx}+D v_x$ with
   $D=2A_x+A+2A m_x/m$.
2. Solve $\chi_t=A\chi_{xx}+D\chi_x$ from $\chi=x$, with
   $\chi-x$ periodic. Its derivative $j$ solves
   $j_t=(A j_x+D j)_x$ from one. Thus $j$ is bounded above
   and away from zero, and $j_x$ is bounded with a Dini modulus.
   Writing $v(t,x)=u(t,\chi(t,x))$ gives
   $u_t=\mathcal A u_{zz}$ where $\mathcal A(t,\chi)=Aj^2$.
   The spatial derivative $\mathcal A_z=A_xj+2Aj_x$ in these
   coordinates is bounded with a Dini modulus, since the inverse
   map is uniformly Lipschitz.
3. In the new coordinate solve $m_{0,t}=(\mathcal A m_0)_{zz}$
   from one. This is the same divergence equation with drift
   $\mathcal A_z$. The last application bounds $m_0$ above and
   away from zero and $(m_0)_z$ uniformly. No estimate of
   $\mathcal A_{zz}$ is needed.

## Curvature divided by the adjoint solution

Write $P=(\log u)_z$, $R=u_{zz}/(m_0u)$,
$D_0=(\mathcal A m_0)_z/m_0$, and define
$$
 \mathcal P=\partial_t-\mathcal A\partial_{zz}
       -(2\mathcal A P+2D_0)\partial_z .
$$
Since $u_{zz}$ and $m_0$ solve the same adjoint equation,
$u_{zz}/m_0$ solves the equation with diffusion coefficient
$\mathcal A$ and drift $2D_0$. Dividing once more by $u$ gives
$$
 \mathcal P R=2D_0 P R,\qquad
 \mathcal P P=(\mathcal A_z-2D_0)P_z+\mathcal A_z P^2 .
$$
Take $\delta>0$ with $\delta\sup m_0\le1/2$ and set
$H=R-\delta P^2$. When $H\le0$,
$$
 P_z=m_0H-(1-\delta m_0)P^2,\qquad
 c(|H|+P^2)\le -P_z\le C(|H|+P^2).
$$
The product rule yields
$$
 \mathcal P H=2D_0 P R-2\delta P
 [(\mathcal A_z-2D_0)P_z+\mathcal A_z P^2]
 +2\delta\mathcal A P_z^2 .
$$
The first two terms cost at most $C(|H|+P^2)^{3/2}$.
The positive square therefore gives $\mathcal P H\ge c H^2-C$
on $H\le0$. The negative barrier
$-K(1+(t-s/2)^{-1})$ and first contact give $H\ge-C/s$
on $[s,2s]$, uniformly in the initial positive smooth density.

Returning to price, take $G=(\log v)_x=jP$. Then
$$
 G_x=j_x P+j^2P_z
 \ge j_xP-(1-\delta m_0)G^2-C/s .
$$
Absorb the linear term using the positive lower bound of $m_0$.
This proves (2) since $J=1+a_x/a+m_x/m$ is bounded.

## Passage to the original target

Use the periodic approximations and scalar law convergence of
[scalar curvature](SCALAR_CURVATURE.md) on each slab. Blending
with a constant and mollifying preserve (1) up to a constant
times $\omega(h)+h$. For clarity one may identify the limit
of $m$ by compactness, without passing derivatives of $\chi$
or $m_0$. The bounded flux of the equation for $m$ and the
spatial Lipschitz bound give a uniform time modulus $C\sqrt r$
by averaging on intervals of radius $\sqrt r$ for a time
increment $r$. Extract a locally uniform limit with bounded
weak spatial derivative.

Set $\beta=1-\theta\in(0,1)$. Inequality (2) for the smooth
problems says $(v^\beta)_{xx}\ge-(C/s)v^\beta$.
At each fixed date the local $L^1$ mass of $v^\beta$ on
bounded intervals is bounded by the mass of $q$ and the lower
bound on $m$. This implies local uniform boundedness and
equicontinuity: on a larger interval add to $v^\beta$ the
convolution of $(C/s)v^\beta$ restricted to that interval with
$|x|/2$. The sum is nonnegative convex in the interior with
bounded integral. Its interior values and slopes are bounded
by convexity, and the added function is uniformly Lipschitz.
Thus weak convergence of the scalar law at each date identifies
the locally uniform limit of $v^\beta$ as $(q/m)^\beta$.
The differential inequality passes against nonnegative tests.
Local positivity follows from scalar ellipticity under the
retained positive-strip assumptions. The chain rule for a
locally Lipschitz function with measure second derivative gives
(2) for $G=(\log(q/m))_x$ (equivalently differentiate
$(v^\beta)_x/(\beta v^\beta)$). Use dyadic slabs to select
the auxiliary $m$ measurably. No time derivatives of $G$ enter.

Finally $\int q G^2$ is bounded by a constant times one plus
the marginal Fisher integral, finite on strips under the joint
score assumption by conditional Jensen. The extra cutoff term
in integrating $aq G\partial_x\Phi$ by parts vanishes by
Cauchy-Schwarz, boundedness of the ratio entropy $\Phi$ and
unit mass. The favorable singular measure can be discarded
before removing cutoffs. The remainder $J$ is bounded, so the
weak spatial price proof applies with backward cost $O(1/t)$.

The result does not treat arbitrary Lipschitz spatial targets or
remove the joint comparison hypotheses. It is an analytical
proof, not a Lean certificate.

[The spatial quadratic form](FULL_TARGET_FORM.md) replaces the Dini modulus by local parabolic integrability for the full target (H), retaining the joint comparison hypotheses.
