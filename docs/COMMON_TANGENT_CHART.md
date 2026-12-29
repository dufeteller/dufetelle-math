# Comparing initial primitives without factorization or a time limit of the target

## Result

Let two calibrated laws start at the same point on the plane.
Use the full target (H). Assume the same Borel primitive coefficients
for both laws. Locally in space, uniformly over small positive times,
assume $V,\eta,\rho$ are bounded and Lipschitz, $V,\eta$ are
separated from zero and $|\rho|$ from one. Assume the drifts locally
bounded uniformly near zero and $\eta$ bounded above globally.
No growth bound on $V$ at infinity is used. In particular there
is no product assumption on $V(t,x,y)$.

Assume the conditional means $m_i$ have local two-sided positive
bounds and each admits a chart $Z_i$ of class $C^{1,2}$ at positive
times, normalized by $Z_i(t,x_0)=0$, such that locally in price
$$
 Z_{i,x}-\sqrt{m_i}=o(1),\qquad
 t(|Z_{i,t}|+|Z_{i,xx}|)=o(1). \tag{1}
$$
Use essential bounds for measurable data. The target is deliberately
left inside the transformed covariance. The conclusions are
$$
 \sup_{x\in K}\left|\int_{x_0}^x
       (\sqrt{m_1(t,z)}-\sqrt{m_2(t,z)})\,dz\right|\to0
 \tag{2}
$$
for every compact price interval, and local weak-star convergence
of the difference of the square roots to zero. If both families
of square roots have uniformly bounded variation locally in price,
$m_1-m_2\to0$ in every finite local $L^p$ by compactness.

If in addition $a,V,\eta,\rho$ have locally uniform initial limits,
the means converge to the same profile strongly in all finite
local $L^p$ **without** the variation bound. The profile is
specified below. The conclusions are along admissible dates.
Neither (2) nor this strong trace compares laws at positive times.

## 1. Common time-dependent tangent coefficients

Fix any sequence $T\downarrow0$. After extraction the two
$Z_i(T,\cdot)$ converge locally uniformly to increasing locally
bi-Lipschitz charts $Z_i^*$ by (1). As in
[moving primitives](CORRELATED_PRIMITIVE_TRACE.md) freeze each
chart on $[0,\delta_T T]$, with $\delta_T$ tending slowly to zero.
On compact rectangles throughout the rescaled interval $[0,1]$
these charts converge uniformly to the same respective limits.
The integrated absolute transformed drift tends to zero and the
integrated spatial supremum of the covariance error tends to zero
relative to the following matrix in physical coordinates:
$$
 C_T(s,x,y)=
 \begin{pmatrix}
 aV & \rho\eta\sqrt{aV}\\
 \rho\eta\sqrt{aV} & \eta^2
 \end{pmatrix}(Ts,x,y).
$$
Indeed on $s\ge\delta_T$ the first noise amplitude after changing
price is $Z_{i,x}\sqrt{aV/m_i}$. Occupation removes exceptional
price sets. On the first interval the loadings are locally bounded.
One diagonal choice of cutoff handles increasing compact rectangles.

Extract again so $C_T$ and $a(Ts,x)$ converge weak-star in
rescaled time on a countable dense set of spatial points. Extend
the limits $\bar C,\bar a$ by uniform spatial Lipschitz bounds on
compacts, using the same null set of times for the countable
bounds. Uniform local ellipticity is preserved. Along any fixed
continuous spatial path in a compact the same weak-star convergence
holds, by approximating the path by finite-valued step functions.
For chart $i$ the limiting matrix at $(z,y)$ is therefore
$$
 C_i(s,z,y)=\bar C(s,(Z_i^*)^{-1}(z),y).
$$
This holds on compact subsets inside the chart: inversion there
is uniformly stable, and the original $C_T$ are uniformly spatially
Lipschitz there. Local chart errors are understood in integrated
essential supremum. The matrix square roots are locally Lipschitz
in space uniformly in time by ellipticity. We average covariances,
not Brownian loadings.

## 2. Endpoint costs for the extracted sequence

For a fixed $0<s\le1$ define the action of an absolutely continuous
path from the start by
$$
 I_s(\zeta)=\tfrac12\int_0^s
       \dot\zeta^\top C_i(v,\zeta)^{-1}\dot\zeta\,dv .
$$
Use infinite cost for other paths. The scalar action uses $\bar a$.
We record the probability arguments since weak time convergence
does not by itself give uniform convergence of the noise amplitudes.

**Lower bound.** For a path inside a compact chart neighborhood,
put $k(v)=C_i(v,\zeta(v))^{-1}\dot\zeta(v)$. In original time use
the predictable Brownian shift
$\Sigma_T^\top k(v)/T$ up to exit from that neighborhood, where
$\Sigma_T$ is the actual transformed loading along the solution
at date $Tv$. Local boundedness gives Novikov for fixed $T$,
using $k\in L^2$. Under the equivalent law the added rescaled
velocity is the actual covariance times $k$. The stopped
martingale vanishes uniformly in probability by its $O(T)$ bracket.
The compact drift errors vanish, also when a bounded loading error
is multiplied by $k$ by truncation. Along the fixed path the
covariance integrals against $k$ converge uniformly in the upper
time endpoint by weak-star convergence and equicontinuity.
Spatial Lipschitz bounds on the approximating matrices and
Grönwall with coefficient $C|k|$ now give convergence to $\zeta$
without exit with probability tending to one. The entropy times
$T$ tends to $I_s(\zeta)$ by the same convergence against
$k\otimes k$. Binary entropy gives the lower probability exponent
$-I_s(\zeta)$ for open terminal neighborhoods. The same proof
applies to the scalar diffusion.

**Upper bound on a compact.** Consider paths remaining in a fixed
physical rectangle. For each deterministic step function $k$ the
stochastic exponential for the transformed martingale with
integrand $k/T$, stopped on a larger rectangle, gives the following
local cost at a continuous path $\zeta$:
$$
 \int_0^s k\cdot d\zeta-
 \tfrac12\int_0^s k^\top C_i(v,\zeta(v))k\,dv .
$$
The first integral is a finite sum of increments. Indeed on a
uniform tube the drift error vanishes and the bracket integral
after division by $T$ differs from its fixed-path limit by
$o(1)+O_k(\text{tube radius})$. This gives the local upper bound
by Markov's inequality. The supremum over step functions is
exactly $I_s$: finiteness forces the increment functional to be
bounded on $L^2$ by scaling, hence the path has square integrable
derivative. Completing the square and using density gives equality.

For completeness, compact tube covers suffice at every finite
cost. Stopped martingale increments on a dyadic mesh of size
$2^{-j}$ exceed $A2^{-j/4}$ with probability at most
$C2^j\exp(-cA^2 2^{j/2}/T)$ by the uniform bracket bound.
Summing and chaining gives compact Hölder sets with arbitrarily
large exponential cost of the complement. The transformed path
differs from the martingale plus start by a uniformly vanishing
drift in sup norm. Thus along any sequence of retained paths one
can extract a uniformly convergent subsequence. The limiting
paths for a closed endpoint constraint satisfy that constraint
in the limiting coordinates. A finite cover by the local tubes
above proves the upper bound: otherwise a retained path sequence
outside the cover would have a limit in the covered compact set.

Physical price exits have arbitrarily large cost by the scalar
maximal estimate in [necessary wing growth](NECESSARY_WING_GROWTH.md).
Factor exits do too: on a fixed large rectangle the stopped drift
is bounded, and the factor bracket is bounded by $T\sup\eta^2$.
First enlarge the rectangle, then take $T$ small. The scalar
upper bound uses the same arguments in dimension one.

## 3. Comparing two unknown charts

Use independent Euclidean controls in the representation
$\dot\zeta=C_i^{1/2}h$, with $\int_0^s|h|^2\le R^2$.
For any finite budget all these paths stay in a compact physical
set common to both charts and all $s\le1$. Indeed the vertical
excursion is at most $R\sup\eta$. The lower bound at every
positive intermediate endpoint and the scalar Gaussian terminal
tail give $|x-x_0|\le C R$ there. Apply this reasoning first
before any possible chart exit: approaching a finite endpoint
of the chart would require unbounded physical price, which has
just been excluded. The constant may be enlarged for small $R$.
Thus the controlled ODEs exist on the full horizon. Reachable
sets for closed budgets are compact by uniform equicontinuity,
weak control compactness and spatial Lipschitz continuity.

Write $x_\pm(s,R)$ for the extreme scalar endpoints with that
budget. The two extrema vary continuously with budget by scaling
controls and uniform ODE stability. They are strictly outward
increasing with budget by adding a small constant signed control
to an optimizer. The difference of the two scalar trajectories
solves a linear equation with integrable coefficient and a forcing
of strict sign. Every intermediate endpoint is attained by control
interpolation.

The horizontal extrema in chart $i$ are exactly
$Z_i^*(x_\pm(s,R))$. For the inclusion into the scalar range,
a path ending strictly beyond it would contradict the scalar upper
bound by the joint lower bound and compactness for slightly larger
budgets. Conversely a strict shortfall of the joint extremum would
leave a scalar endpoint strictly beyond it at a slightly smaller
budget. Its open neighborhood has the scalar lower bound at that
smaller cost and the joint upper bound at cost at least $R^2/2$.
This contradicts equality of the terminal marginals. No equality
of price path laws was used.

Set
$$
 \Delta(s)=\sup_{x_-(s,R)\le x\le x_+(s,R)}
                    |Z_1^*(x)-Z_2^*(x)|.
$$
The endpoints are continuous in $s$ by extending controls by zero
or truncating them, with endpoint error $O(R\sqrt{|\Delta s|})$.
Run the two joint systems with the same control up to $s$. At
each earlier time $v$ both physical prices are in the scalar
interval for $(v,R)$. Consequently
$$
 |x_1-x_2|\le C_R(|z_1-z_2|+\Delta(v))
$$
by the inverse Lipschitz estimate. Grönwall for the two controlled
equations gives
$$
 |\zeta_1(s)-\zeta_2(s)|
 \le C_R\int_0^s |h(v)|\Delta(v)\,dv
 \le C_R R\left(\int_0^s\Delta(v)^2dv\right)^{1/2}.
$$
The estimate is uniform over all smaller budgets as well. Taking
differences of horizontal extrema at every such budget covers
the whole scalar interval. Therefore
$\Delta(s)^2\le C_R^2 R^2\int_0^s\Delta(v)^2dv$, forcing
$\Delta=0$. Increasing $R$ exhausts the price line by scalar
ellipticity. This proves equality of the two charts for each
common extraction and hence (2) and the weak-star assertion.
No unique tangent in time is needed.

## 4. Strong trace when the primitives have limits

In this case the preceding uniqueness applies also to charts
extracted along different sequences of the same law, since the
limiting matrices are identical and time independent. Denote the
unique chart by $Z_*$. The scalar extrema at unit time are now
$d^{-1}(\pm R)$, with $d(x)=\int_{x_0}^x a_0^{-1/2}$.
The maximal oriented horizontal reach is
$L_e(R)=e Z_*(d^{-1}(eR))$. For a.e. radius it is differentiable.
At every optimizing endpoint the maximum outward horizontal
speed is $\sqrt{a_0(x)V_0(x,y)}$. Appending and truncating
unit-speed segments as in the variational profile argument gives
$$
 V_0(x,y)=L_e'(|d(x)|)^2/a_0(x)=Z_*'(x)^2
$$
at those endpoints. Time independence permits reparametrization
by length. The strict endpoint cost gap, scalar density lower
bound and positivity proof of
[strong conditional traces](STRONG_CONDITIONAL_TRACE.md)
now apply with $m_*(x)=Z_*'(x)^2$ and no factor $v$.
Indeed all finite-budget endpoints are compact, the upper bound
in section 2 excludes separated terminal multipliers at strictly
higher cost, and $\sqrt{m_t}$ converges weak-star to $Z_*'$ by
differentiation of the primitives. This proves the claimed strong
local convergence.

The chart regularity (1), local mean bounds, real factor and
bounded factor volatility are additional restrictions. No
positive-time uniqueness follows here. This argument is analytical
without Lean verification.

[Last-interval control comparison](TERMINAL_CONTROL_SPLICE.md) gives strong comparison under (H) with no time limit for price or factor noise and no variation bound.
