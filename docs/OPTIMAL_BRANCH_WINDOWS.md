# A local time average only on optimal endpoints

Retain the assumptions of [full target comparison](FULL_TARGET_BRANCH_TRACE.md)
except for the profile $V_0$ and its primitive condition. On a
common tangent extraction write $d=Z'^2$ and let $S(s,x)$ be the set
of terminal factors minimizing the joint tangent action at horizontal
coordinate $Z(x)$ and horizon $s$. For fixed $0<\delta<1$ and compact
price interval $J$, set $B=[\delta,1]\times J$. Write
$$
 [g]_\tau(t)=\tau^{-1}\int_0^\tau g(t+v)\,dv,\qquad
 \tau=\epsilon T^2.
$$
Only the time argument is averaged. It suffices that
$$
 \liminf_{\epsilon\downarrow0}\limsup_{T\downarrow0}
 \int_B\left(\max_{y\in S(s,x)}
 \{[aV]_\tau(Ts,x,y)-[a]_\tau(Ts,x)d(x)\}\right)_+\,ds\,dx=0. \tag{1}
$$
The inner limit is on the extraction. Then both means converge to
$d$ in every finite $L^p(B)$ along it. If the test holds on a further
extraction of every sequence for the chosen box, the difference
converges to zero there without extraction.

## 1. Conditional localization

The endpoint sets are nonempty and uniformly bounded on $B$ by
the scalar budget and bounded factor volatility. Their graph is
closed by compactness of bounded action paths and continuity of
the minimum value. For varying horizons extend paths by waiting
to time one and take weakly convergent controls. The paths converge
uniformly on extraction, so spatial continuity on the common compact
and weak control convergence pass the integral equations to the limit.
Lower semicontinuity of energy gives optimality. Thus $S$ is measurable
as a compact-set-valued function (hitting a closed set is closed).
For either conditional section we have
$$
 \int_B P(Ts,x)[1\wedge\operatorname{dist}(\cdot,S(s,x))]\,ds\,dx\to0.
$$
Indeed at fixed horizon restrict prices to a compact set of arbitrarily
large measure on which $S$ is Hausdorff continuous by Lusin's theorem.
At each such price, on a fixed bounded factor box, the closed set at
distance at least $r/2$ from the base endpoint set has a strict cost
gap if nonempty. The terminal upper bound and scalar density lower
bound of [factor comparison](AVERAGED_FACTOR_COMPARISON.md) make its
integrated conditional mass negligible on a small price neighborhood.
On the Lusin set shrink this neighborhood to ensure that distance
at least $r$ implies the base exclusion. Use a finite cover, the
conditional tail estimate and then bounded convergence in horizon.

## 2. Moving the time average

For either $G=aV$ or $G=a$ and bounded price weight $b(x)$,
$$
 \lim_{\epsilon\downarrow0}\limsup_{T\downarrow0}
 \left|\int_B b(x) P(Ts,x)[G(Ts,x,\cdot)-[G]_\tau(Ts,x,\cdot)]
 \,ds\,dx\right|=0. \tag{2}
$$
Truncate in factor first, using the uniform exponential square bound
also at the shifted dates and the conditional tails at the original
dates. Approximate the truncated coefficient by a finite sum of
$w(t,x)\psi(y)$ as in the linked proof, and approximate $b1_J$ in
$L^1$ by smooth compact tests. All errors are uniform in the averaging
window at sufficiently small times for a fixed truncation.

For a fixed summand replace $P[\psi]$ by the normalized convolution
$f_h$ from that proof at $h=T\epsilon^{1/4}$. The error vanishes in
the iterated limit: on the good set of section 3 there it is bounded
by $C L\epsilon^{1/4}+o_T(1)$ for fixed $L$ and sufficiently small
$\epsilon$, and the exceptional contribution is $O(L^{-2})$.
The exponential kernel tail outside the larger interval tends to zero
for all sufficiently small fixed $\epsilon$ since its exponent is at
most $(C-c\epsilon^{-1/4})/T$. The ordinary convolution test error
is $O(h)$. These estimates apply equally to $w$ and its moving average.
Now change variables in time for each shift $v\le\tau$. On the overlap
the change in $f_h$ is at most $C\tau/h^2=C\sqrt\epsilon$ by the
quotient derivative estimate. The two end intervals cost $O(\tau/T)$.
This proves (2) by sending $L$ to infinity after the two limits.

## 3. One upper bound suffices

Use (2) with weights one and $d$. On every fixed factor compact
containing the optimal endpoints the averaged residual is uniformly
Lipschitz in the factor. By section 1 its conditional expectation is
bounded above in integrated form by its maximum on $S$ plus $o(1)$,
using the same tail bound outside a sufficiently large box.
Consequently (1) gives
$$
 \limsup_T\int_B a(Ts,x)(m(Ts,x)-d(x))\,ds\,dx\le0 .
$$
The chart test against $a(Ts,x)Z'(x)$ in the linked proof removes
the linear term and leaves a nonnegative weighted square. This proves
the assertion. Under the earlier primitive condition, the averaged
residual on $S$ is uniformly $o_T(1)/\epsilon$ for fixed $\epsilon$
at regular points since $V_0=d$ there by the terminal identity.
Thus (1) includes that condition.

## 4. A critical oscillation outside the optimal set

In the two-branch example of [fast branch comparison](FAST_BRANCH_TRACE.md)
add to the multiplier
$$
 \tfrac12\min(1,(|y|-4)_+)\sin(1/t).
$$
Its time primitive at $|y|\ge5$ is
$\tfrac12 t^2\cos(1/t)+O(t^3)$ by two integrations by parts.
The earlier little-oh test fails. The effective covariance is unchanged.
Every optimal factor path stays in $[-4,4]$: clipping to this interval
preserves the horizontal variance everywhere and strictly decreases
the vertical action for any path leaving the interval, with terminal
factor free. Thus the new term vanishes on all optimal endpoints.
The remaining fast sine has average $O(T/\epsilon)$ on the specified
windows and the effective multiplier equals $d$ on the optimal set
almost everywhere. This proves (1) in the tangent example.

This does not treat arbitrary critical oscillations on the optimal
branches themselves. No existence of charts for the example is claimed.
The argument is analytical and does not identify positive-time laws
or trajectory laws.

[Critical phase dynamics](CRITICAL_BRANCH_PHASE.md) proves a chart obstruction on the optimal branches themselves.
