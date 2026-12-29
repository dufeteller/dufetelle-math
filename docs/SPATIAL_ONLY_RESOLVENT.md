# Fixed-resolution uniqueness with spatial weak continuity alone

Use the coefficient and joint point setting of
[weak continuity resolvent](WEAK_CONTINUITY_RESOLVENT.md).
Keep the centered conditional moment of order $\beta>1/2$ on
one reference law. Replace the space-time continuity test by
$$
 \sup_{t,x,l:\ R_x|x-l|\le b}
 d_{\rm BL}(\pi_{t,x},\pi_{t,l})\longrightarrow0
 \quad(b\downarrow0),\qquad R_x=\sqrt{1+(x-x_0)^2}.
 \tag{1}
$$
It suffices to take the supremum over a full measure set of dates,
using spatial versions at those dates. Add the following conditions:

* The scalar marginal has positive interval masses and uniform
  local doubling up to radius $c t/R_x$ on a short initial interval.
  On each remaining positive strip take doubling up to $c_{\rm strip}/R_x$.
* $V$ has bounded time derivative and is uniformly continuous in
  price uniformly in the other variables, with the bounded factor
  derivatives of the parent note. Use classical derivatives for
  the time and factor tests below.

Then the nonlinear continuous path laws agree. No temporal
continuity of the conditional probabilities is assumed or asserted.
The doubling hypothesis is an extra restriction on the scalar
law. For example the [scalar bridge class](SCALAR_BRIDGE_SCORE.md)
has it. No derivative of the target is used below.

## 1. Central entrance with a fixed metric

Use the fixed small resolvent length $e$ and accuracy $\eta$ of
[fixed factor resolvent](FIXED_FACTOR_RESOLVENT.md). The centers
of the conditional moment can be chosen with size $\le C(1+R_x^2)$
uniformly in time. Indeed the SDE bounds give fixed compact price
and factor intervals carrying arbitrarily high marginal masses.
At each regular date some price in the compact interval has more
than half its conditional mass in the factor interval. Its center
is bounded. Chain in price using (1) and the parent ball comparison.
Also $d_{\rm BL}(\pi_{t,x_0},\delta_{y_0})\to0$ at regular dates:
average using the concentrating price law, (1), and convergence of
the autonomous factor to its initial point.

Let $F$ be the polynomial floor in the parent proof and $r_c$
the mixture of $K_e(y-y_0)$ with a sufficiently small fixed amount
of $F(y-y_0)$. By the weighted continuity and tail argument there,
$r_c$ meets the chi-square tolerance on $|x-x_0|\le 4a_0$ for
some fixed $a_0>0$ and all sufficiently early regular dates.
Indeed the centers are uniformly bounded here and one first
chooses the floor mass, then the weak distance tolerance.

Test the smoothed tail equation with $1/r_c$ and a squared fixed
price cutoff supported in this region, equal to one on
$|x-x_0|\le3a_0$. Its derivative costs only $C E_c$ plus
$C\exp(-c/t)$ on the transition annulus by the outward tail
estimate. The tilted-density argument of the parent note supplies
all strip tests. Since $E_c(t)\le C\sqrt t$, integration from
zero yields $E_c(t)\le C\exp(-c'/t)$. In particular this entrance
estimate costs no derivative of a time-dependent metric.

## 2. A regular probability-to-density map

For a probability $\nu$ satisfying the uniform centered moment
bound define $m_\nu$ by $\int\arctan(y-m_\nu)d\nu=0$.
This unique root stays a bounded distance from any admissible
center by the moment bound, and $\int(1+(y-m_\nu)^2)^{-1}d\nu$
is bounded below uniformly. Apply the truncated mixture construction
of Section 3 of the parent proof to $\nu$ at this center, with
a smooth cutoff. Replace $K_e$ in that construction by its
convolution with a fixed smooth compact probability of sufficiently
small radius. Call the output $r(\nu)$. Its factor log slope is
still at most $1/e$. The extra smoothing changes the kernel by
a uniformly small relative error by the original log slope.
By choosing the floor mass, truncation and smoothing in order,
$r(\nu)$ meets the tolerance for $S\pi$ whenever $\pi$ is
sufficiently close to $\nu$ in bounded-Lipschitz distance and
both satisfy the stated centered moment bound (enlarge that
bound by a fixed constant for mixtures of nearby profiles).

For a differentiable family in the dual of bounded $C^2$ tests,
$$
 |\partial\log r(\nu)(y)|\le C\|\partial\nu\|_{(C_b^2)^*}.
 \tag{2}
$$
Indeed implicit differentiation bounds the center derivative by
the same right side. All source tests in the compact truncation
and their first two factor derivatives are bounded by a constant
times $F(y-m_\nu)$, by exponential kernel decay and fixed truncation.
The center derivatives satisfy the same bound. Divide by the
positive floor. It suffices here to apply the quotient rule to
the individual scalar tests along the weak equation, with the
displayed dual norm understood as a uniform bound on those tests.

## 3. Instantaneous compensation without a delayed switch

Put $h=t/R_x$. For fixed large $L$ average the conditional laws
against the price law with bump
$\chi(l)=(1-((l-x)/(Lh))^2)_+^4$, normalized by $Q=\int\chi\,dq_t$.
Call the resulting factor probability $\nu$. By (1) it is uniformly
weakly close to the center slice as $t\downarrow0$ for fixed $L$.
All contributing centers are within bounded distance by the
ball argument. Put $m=\int V(t,x,y)d\nu(y)$ and
$B=\operatorname{Var}_{\pi_{t,x}} V(t,x,\cdot)$, $n=\pi_{t,x}(V)$.
The wide-bump calculation in [delayed mean](DELAYED_CONDITIONAL_MEAN.md)
applies at length $h$: on the support $t/R_l$ is comparable to
$h$ as $Lt\to0$. In particular the normalized integrals of
$|\chi'|,|\chi''|$ are bounded by $C/h,C/h^2$ independently of
$L$, using boundary layers of width $h$ and doubling. For
$H=\int a(\chi''-\chi')dq_t/(2Q)$,
$$
 -C/(L^2 h^2)\le H\le C/h^2 .
$$
The lower bound follows pointwise from the bump polynomial for
$Lh\le1$. For bounded $C^2$ factor tests $\varphi$ of norm at most one,
the joint equation gives, uniformly,
$$
 \partial_t\nu(\varphi)=
 H\,\operatorname{Cov}_{\pi_{t,x}}(\varphi,V)/n+o_L(1)/h^2 .
$$
Indeed the pure price bracket is
$\pi_{t,l}(\varphi V(t,l,\cdot))/n(t,l)-\nu(\varphi)$;
(1) and uniform price continuity permit replacement at the center.
Mixed and factor derivatives cost $C/h+C$, moving bump derivatives
$C_L/t$, all lower order. The same computation with $V(t,x,\cdot)$
as test adds only a bounded explicit time derivative. Differentiating
the price bump and subtracting its normalized average gives
$\|\nu_x\|_{(C_b^2)^*}\le o_L(1)/h$ by (1).
To avoid differentiating $V$ in price in $m$, one can impose a
bounded first price derivative, or use the following mollification:
replace $V(t,x,\cdot)$ in $m$ by a fixed spatial convolution within
uniform error $\zeta$. The leading covariance changes by at most
$C\zeta$, the price derivative is bounded for fixed $\zeta$ and
the time and factor bounds persist. Use this mollified $m$ below.

For $w_f=\exp(-Pm)/r(\nu)$ and any fixed energy constant $C_0$,
(2) now yields
$$
 h^2(\partial_t\log w_f+C_0|\nabla\log w_f|^2)
 \le C\sqrt B-P h^2 H_+ B/n+
 C(1+P)L^{-2}+CP\zeta+o_{L,P,\zeta}(1)
$$
where the first term can more precisely be taken as
$C h^2 H_+\sqrt B$ (from the absolute value of $H$).
Use this sharper term. Maximization in $\sqrt B$ costs $C/P$
since $h^2 H_+\le C$. First fix $P$ large, then $L$ large,
then $\zeta$ small and then the horizon short. The entire right
side is at most any prescribed $\epsilon>0$. The log price
derivative is $o(1)/h$ and the factor derivative is bounded.
The sign of the time term must be retained.

## 4. Joining the metrics and closing

Use $w=(1-\theta(x))/r_c+\theta(x) w_f$ with a smooth cutoff
zero up to radius $a_0$ and one beyond $2a_0$.
Both slice coercivities hold on the transition region and
the energy inequality is linear in the weight. The two weights
have bounded ratio on this annulus by the common polynomial
floor and bounded centers. The extra cutoff derivative costs
a constant after Young. More explicitly one may sum the two
energy inequalities with cutoff squares adding to one, using
the bounded ratio to estimate the cutoff errors. Thus the
time-gradient cost is at most
$C_\epsilon+C\epsilon |x-x_0|^2/t^2$ since $R_x^2\le
(1+a_0^{-2})|x-x_0|^2$ off the central region. The factor
multiplying $\epsilon$ is independent of $P,L,\zeta$.

The metric is bounded above by a fixed polynomial in price and
factor, uniformly for early dates. Its upper bound can be chosen
independently of $P$ since $m$ is positive. The smoothed outward
tail estimate and Section 1 imply $E=\iint w(SP_{\rm tail})^2
\le C\exp(-c/t)$, using the central metric inside $a_0$ and
the outward estimate elsewhere. For $Y=\log(C'/E)$ with $C'$
large, Gaussian tail splitting at $|x-x_0|^2=C_2 tY$ gives
$$
 E'\le C_\epsilon E+C_3\epsilon E Y/t .
$$
The splitting exponent $C_2$ and $C_3$ are independent of the
small coefficient. On positive strips zeros propagate by Osgood.
If $E(t_*)>0$, backward integration gives
$Y(t)\le C_{t_*,\epsilon}t^{-C_3\epsilon}$, contradicting
$Y(t)\ge c'/t$ for $C_3\epsilon<1$.

On any remaining closed positive strip use the same map without
the exponential correction and a bump of radius $\delta/R_x$.
Choose $\delta$ small for (1) and doubling. Direct differentiation
costs $C_{\rm strip}R_x^2$ in time and $C_{\rm strip}R_x$ in
price. Apply ordinary strip Osgood starting from a date of
agreement. Inversion gives equality of state laws at every date
and the separate fixed-mean cylinder argument gives equality of
path laws.

The spatial continuity, centered moment, doubling and coefficient
restrictions remain additional hypotheses. This proof does not
derive them from (H), (L), (C), and is not Lean certified.
