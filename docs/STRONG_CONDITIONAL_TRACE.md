# Strong conditional multiplier traces without a BV assumption

## Statement

Use [moving spatial primitives](CORRELATED_PRIMITIVE_TRACE.md)
including its chart hypothesis (1), but **delete** the variation
bound in its strong convergence conclusion. On
$\mathcal I=\{x:|d(x)|<R_*\}$ define
$$
 M_*(x)=L_e'(|d(x)|)^2,\quad e=\operatorname{sign}(x-x_0),
 \qquad m_*=vM_*
$$
at differentiability radii and $M_*(x_0)=F(y_0)$. Values on the
remaining null set are immaterial. Then for every compact interval
$K\subset\mathcal I$,
$$
 \int_K E\big[|V(t,x,Y_t)-m_*(x)|\mid X_t=x\big]\,dx\to0,
 \qquad \|m(t,\cdot)-m_*\|_{L^p(K)}\to0\quad(1\le p<\infty).
 \tag{1}
$$
The measure in the first integral is Lebesgue measure in price,
not the concentrating price law. No additional moment hypothesis on
the positive multiplier is needed for (1). Use the same full-measure
set of times as in the chart theorem.

With the additional bound, for each such $K$ and every finite $p>1$,
$$
 \limsup_{t\downarrow0}t\log E[1_{\{X_t\in K\}} V(t,X_t,Y_t)^p]
 \le0 , \tag{2}
$$
there is also convergence in local essential supremum on open
regions of differentiability of the reach with continuous derivative.
In particular this applies to the pure exponential with constant
factor volatility and correlation and at most linear factor drift,
under the other assumptions of the chart theorem.

## 1. A strict cost gap at a differentiability radius

Fix a price $x$ with $r=|d(x)|<R_*$ where the indicated derivative
exists. In the limiting horizontal coordinate $Z_*$ its level is
the extremal level $eL_e(r)$. Every frozen path reaching that level
with length at most $r$ must be optimal and have terminal multiplier
$F(y)=M_*(x)$. Indeed strict increase excludes shorter paths, and
extending by a small maximal-speed segment and truncating the last
segment give respectively the right and left derivative bounds of
[variational profiles](VARIATIONAL_MEAN_TRACE.md). For $r=0$ the
only zero-length endpoint is the starting point.

For any $\epsilon>0$ the terminal event of reaching a sufficiently
small closed price neighborhood $J$ of $x$ with
$|V(t,X_t,Y_t)-m_*(x)|\ge\epsilon$ has probability at most
$$
 \exp(-(r^2/2+c)/t) \tag{3}
$$
for some $c>0$ and all sufficiently small admissible dates.
To see the strict gap, choose $l_0$ strictly between $r$ and
$R_*$, stop at factor levels of intrinsic distance greater than
$l_0$, and choose price cutoffs with exit exponent strictly below
$-l_0^2/2$. Frozen endpoints at length at most $l_0$ form a
compact set: parametrize by constant speed, use the compact
factor range, bounded horizontal speed and weak compactness of
the control ball. Uniform convergence of paths and weak convergence
of controls pass the controlled equations to the limit.
If there were no gap, a sequence with lengths tending down to
$r$, prices tending to $x$ and separated terminal multipliers
would limit to an optimal endpoint violating the preceding identity.
Use continuity of $vF$ and local convergence of the primitive
multiplier, allowing half the separation in this compact argument.

For the probability estimate apply the smooth distance test of
section 3 of moving spatial primitives to the terminal endpoint
rather than the crossing line. On the stopped region the terminal
chart converges uniformly and the limiting distance is continuous.
Thus the separated event requires distance at least $r+c'$ for
some $c'>0$ or exit. The integrated loading error is $o(1)$ in
rescaled time and the drift contributes $o(1)$ for fixed smoothing.
The same exponential martingale bound gives (3) after reducing
$c$. Price cutoffs may be outside $\mathcal I$: the distance
test uses the unrestricted horizontal coordinate, and only the
terminal neighborhood needs identification of the limiting chart.
The argument applies along every subsequence by extracting as in
the chart theorem, with the same strict gap near the terminal
level. Exceptional null price sets do not affect (3).

## 2. Passing from the terminal law to Lebesgue price

For every $\delta>0$ one may shrink $J$ so that for a.e. $z\in J$
and small $t$ the scalar density satisfies
$$
 q_t(z)\ge\exp(-(r^2/2+\delta)/t). \tag{4}
$$
Here are details to keep the sharp exponent. At $(1-\theta)t$
the scalar diffusion has probability of being in any fixed open
interval about $x$ with lower exponent at least
$-r^2/(2(1-\theta))$ in the $t\log$ convention. This follows
by the deterministic control to $x$ in scalar distance, as in
the variational trace proof. Choose $\theta>0$ small so that
the excess cost is below $\delta/3$. For the final $\theta t$
use the scalar Gaussian transition lower bound under (H)
$$
 c_1(\theta t)^{-1/2}\exp(-C_1|z-z'|^2/(\theta t))
$$
from $z'$ in that interval. Choose both intervals sufficiently
small that $C_1|z-z'|^2/\theta<\delta/3$ and integrate the
transition. This uses the scalar Markov process only, whose
terminal density equals the calibrated one. It proves (4).

Take $\delta<c/2$. Writing $R_{t,z}$ for the conditional factor
law, (3) and (4) yield
$$
 \int_J R_{t,z}(|V(t,z,\cdot)-m_*(x)|\ge\epsilon)\,dz
 \le e^{-c/(2t)} . \tag{5}
$$
Both estimates persist after shrinking $J$.

## 3. Positivity supplies the missing strong compactness

The local quantities $M_t$ are bounded above and separated from
zero. The same holds almost everywhere for $M_*$ by weak-star
convergence of the square roots. At almost every $x$ we can
use (5) and also take $x$ to be a Lebesgue point of $m_*$.
Choose arbitrarily small intervals $J$ as above with average
$|m_*(z)-m_*(x)|\le\epsilon$. Positivity gives
$$
 \int_J R_{t,z}[(m_*(z)-V)_+]\,dz
 \le 2\epsilon |J|+m_*(x)e^{-c/(2t)} .
$$
A disjoint Vitali selection covers almost all of the interior of
$K$. Retain finitely many intervals leaving measure at most
$\epsilon$. The remaining cost is bounded by the local essential
supremum of $m_*$ times $\epsilon$. Let $t$ decrease first and
then $\epsilon$ decrease. Thus the integrated negative part
vanishes on $K$.

By conditional Jensen so does $\int_K(m_*-m)_+$. Since $v$ is
positive continuous and the normalized means are locally bounded
away from zero, the negative part of $\sqrt{M_t}-\sqrt{M_*}$
vanishes in $L^1(K)$. Its signed integral tends to zero by the
weak-star conclusion of the chart theorem. Hence its positive
part also vanishes. Local boundedness gives the strong convergence
of $m$ in (1). Finally the identity
$R_{t,z}|V-m_*|=m-m_*+2R_{t,z}[(m_*-V)_+]$
proves the first assertion. This step avoids any uniform
integrability assumption on rare large conditional multipliers.

## 4. A local uniform refinement

Under (2), Hölder applied to the event in (3) bounds its terminal
multiplier expectation with upper exponent at most
$-(1-1/p)(r^2/2+c)$. Choose $p$ large enough to retain a strict
gap over $r^2/2$, and use (4) with sufficiently small $\delta$.
It follows for some $c''>0$ that
$$
 \int_J (|m(t,z)-m_*(x)|-\epsilon)_+\,dz\le e^{-c''/t}
$$
after shrinking constants. Indeed the excess is dominated by
the conditional expectation of $(V+m_*(x))$ on the separated
event. Meanwhile the chart slope condition implies that at
admissible dates the essential oscillation of $m(t,\cdot)$ on
any interval of length $t$ in a fixed compact subset tends
uniformly to zero. Use $m=v a_0(Z_x+o(1))^2$ and
$t\sup |Z_{xx}|=o(1)$. An excess greater than $2\epsilon$
on a set of positive measure in the inner half of $J$ would
therefore cost at least $\epsilon t/2$ on an interval of length
$t$, a contradiction. A finite cover and continuity of the
profile give the stated local uniform result.

For the exponential example (2) follows from the bounded scalar
variance and Gaussian terminal price tails, the Brownian factor
noise and the integral Grönwall estimate for a linear-growth
factor drift. In the latter estimate $\int_0^t |X_s|ds$ has
all fixed exponential moments uniformly near zero by Jensen.
The explicit profile is the one in
[the hyperbolic trace](HYPERBOLIC_MEAN_TRACE.md).

The chart hypothesis and primitive limits remain extra.
Identifying a strong trace still does not identify laws at
positive times. This proof is analytical without Lean verification.

[Common tangent charts](COMMON_TANGENT_CHART.md) compare nonseparable multipliers and allow measurable time oscillations for the weak comparison.
