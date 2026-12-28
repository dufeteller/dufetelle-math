# A variational initial profile and a smooth obstruction to continuous traces

## Result

Let a calibrated law start at $(x_0,y_0)$ with factor in an open
interval $I$. Use (H) and suppose that as time decreases to zero
the primitive coefficients converge locally uniformly to
$$
 a_0(x),\qquad V_0(x,y)=v(x)F(y),\qquad
 \eta_0(y),\qquad \rho_0(y)
$$
respectively for target, multiplier, factor volatility and correlation.
Take continuous positive $a_0,v,F,\eta_0$, continuous
$|\rho_0|<1$ and locally bounded drift uniformly near time zero.
For essential convergence in price and time require the bounds
simultaneously for all factor values on each compact. Assume
$\rho_0$ locally Lipschitz. Write
$$
 d(x)=\int_{x_0}^x a_0^{-1/2},\qquad
 u(y)=\int_{y_0}^y\eta_0^{-1},\qquad
 R_*=\operatorname{dist}(0,\partial u(I)),
$$
with infinite distance for the whole line.
Set $f(u)=\sqrt{F(y(u))}$, $p(u)=\rho_0(y(u))$, and let
$G'=fp$, $G(0)=0$.

Suppose the sections $M_t(x)=m(t,x)/v(x)$ admit continuous
versions forming a relatively compact family locally in price
near time zero, locally uniformly separated from zero. Assume
for each compact price interval $K$ and $0<\delta<1$
$$
 \sup_{\delta\le s\le1}\|M_{st}-M_t\|_{C(K)}
       \longrightarrow0 . \tag{1}
$$
One may use a full-measure set of dates throughout, taking the
supremum only over dates in that set. An existing locally uniform
positive continuous limit implies the required sequential compactness
at zero and (1). Only compactness along sequences tending to zero
is needed.

For $e=\pm1$ and $0<r<R_*$ define
$$
 L_e(r)=\max_{\substack{U(0)=0\\ \int_0^1\dot U^2\le r^2}}
 \left\{eG(U(1))+
 \sqrt{r^2-\int_0^1\dot U^2}\,
 \sqrt{\int_0^1 f(U)^2(1-p(U)^2)}\right\},
 \tag{2}
$$
over absolutely continuous real paths. Then $L_e$ is continuously
differentiable for positive radii in that range and
$$
 \lim_{t\downarrow0}m(t,x)
 =v(x)L_e'(|d(x)|)^2,\qquad
 e=\operatorname{sign}(x-x_0),\quad 0<|d(x)|<R_* .
 \tag{3}
$$
At $x_0$ the limit is $v(x_0)F(y_0)$. Convergence is locally
uniform inside this price region. All optimal paths at a given
radius have the same terminal multiplier $F(y(U(1)))=L_e'(r)^2$.
The coefficient assumptions are local in the factor, so a finite
distance to a boundary restricts the conclusion.

## 1. Reachable prices in frozen coordinates

Take any subsequence with locally uniform limit $M$ and put
$Z(x)=\int_{x_0}^x\sqrt{M/a_0}$. Ignore the possible finite
endpoints of this price chart temporarily. In the coordinates
$(Z,u)$ the frozen controlled velocities are
$$
 \dot U=h_2,\qquad \dot Z=f(U)(\sqrt{1-p(U)^2}h_1+p(U)h_2).
$$
At total squared control cost at most $r^2$ on the unit interval,
integration of the second term gives $G(U(1))$.
Cauchy-Schwarz in the remaining control, with equality by choosing
it proportional to $e f(U)\sqrt{1-p(U)^2}$, proves (2).
Existence follows by weak compactness of the derivative ball,
uniform compactness of its paths and lower semicontinuity of the
energy. All paths stay within $[-r,r]$ in factor coordinates.
The same reach is obtained for length at most $r$ by constant
speed reparametrization. The reach is strictly increasing:
append a segment with fixed factor and positive oriented horizontal
speed. It is locally Lipschitz by cutting off the last segment,
since price speed per unit length is bounded by $f$ on compact
factor ranges.

## 2. Why calibration identifies the reachable interval

For clarity we detail the two small-time bounds along the selected
subsequence $t_j$. In rescaled time $s\in[0,1]$, stopped on any
compact rectangle inside the state space, all coefficients are
uniformly bounded and the covariance and Brownian loadings converge
to the frozen ones in the integral of the spatial sup norm.
Indeed use (1) on $[\delta,1]$ and boundedness on $[0,\delta]$,
then decrease $\delta$. Null price sets are harmless by the price
densities and equivalence of the changes of measure below.

Every frozen path of length $l$ lying in the chart and ending
strictly beyond a price level gives a lower bound $-l^2/2$ on
the lower limit of $t_j$ times the log terminal outward probability.
Use constant speed controls and the deterministic Brownian shifts
$h(s)/t_j$ in original time as in
[the exponential trace](HYPERBOLIC_MEAN_TRACE.md). Relative
entropy is $l^2/(2t_j)$. Under the shifted law the stopped martingale
vanishes uniformly in probability. Compactness of the integrated
bounded velocities gives convergence to the controlled ODE up to
exit. Uniqueness follows by the triangular $U,Z$ equations, using
the ordinary chain rule for the $C^1$ coordinates. Stop in a
rectangle containing the path in its interior. Binary entropy
contraction gives the bound.

Conversely, if a level cannot be reached at length $\le l<R_*$
even in the unrestricted price chart, its upper terminal exponent
is at most $-l^2/2$. Here are details avoiding any assumption on
the coefficients at the boundary. Choose factor endpoints with
$|u|>l$ and finite price endpoints with $|d|>l$ beyond the
target level on its side. Stop on rectangle exit. Price exits
have negligible exponent after choosing the price endpoints
sufficiently far, by the price maximal bound of
[necessary wing growth](NECESSARY_WING_GROWTH.md).
Factor exits and the target level are at frozen length at least
$l$. Use the length distance from the start in the unrestricted
$(Z,u)$ geometry pulled back to physical coordinates. It is
locally Lipschitz: the length of a small straight segment is
bounded by a local constant times its Euclidean length. At
differentiability points its gradient has frozen covariance norm
at most one by the same segment estimate in each direction.
Mollification on a slightly larger compact rectangle gives smooth
approximations with covariance gradient norm at most $1+o(1)$
by continuity and Jensen. For each fixed approximation the stopped
drift is $O(t_j)$ and the bracket is at most
$t_j((1+o(1))^2+o_j(1))$ by integrated convergence.
The exponential martingale upper bound and then removal of
mollification prove the assertion. This argument uses no global
completeness of the factor metric.

The scalar calibrated terminal tail at price $x$ has exponent
$-d(x)^2/2$ by the same one-dimensional upper and lower bounds.
Only terminal laws are identified. In particular every actual
frozen path within the chart satisfies $|d(x_{\rm end})|\le l$
by applying the lower bound to levels just before its endpoint.
An unrestricted path of finite length $l<R_*$ cannot leave the
price chart: truncating just before a first finite chart endpoint
would give $|d|\to\infty$ at bounded length since (H) bounds
$a_0$ above. Thus all the paths used in (2) are legitimate.

For $x_e(r)=d^{-1}(er)$ this gives $L_e(r)\le e Z(x_e(r))$.
If strict, continuity of $L_e$ would give a slightly larger
radius still failing to reach the level, contradicting the scalar
tail by the upper bound. Hence
$$
 L_e(r)=e Z(x_e(r)).
$$
The right hand side is continuously differentiable with derivative
$\sqrt{M(x_e(r))}$. At zero the right derivative of $L_e$ is
$f(0)$ by continuity of the frozen velocities and a unit control
maximizing the initial oriented speed. This proves (3) for every
subsequence and therefore gives the stated convergence.

Finally parametrize an optimal path by length. Appending a short
unit segment maximizing instantaneous oriented price velocity
gives right lower derivative at least $f(U(1))$. Cutting off its
last segment gives left upper derivative at most that value.
Differentiability gives equality even if the maximizing path is
not unique.

## 3. A smooth multiplier for which continuous convergence is impossible

Take real Brownian factor from zero, zero correlation, unit target,
and $F(y)=1+\psi(y)$ for a smooth nonnegative nonzero bump
supported in $(1,2)$. Here $v=1$, $R_*=\infty$ and
$$
 L_+(r)^2=\max_U (r^2-E_U)(1+J_U),\quad
 E_U=\int\dot U^2,\quad J_U=\int\psi(U)
$$
with the same energy constraint. The zero path gives $r^2$.
Any path with $J_U>0$ has $E_U\ge1$. Define
$$
 r_c^2=\inf_{J_U>0} E_U(1+J_U)/J_U .
$$
This is finite and positive by a path dwelling inside the bump.
A minimizing sequence has bounded energy and $J_U$ bounded
away from zero, so compactness as above gives a minimizer $U_*$
with $J_*>0$. For $r\le r_c$ the reach equals $r$.
For $r>r_c$ it is at least
$\sqrt{(r^2-E_*)(1+J_*)}$, which equals $r_c$ at $r_c$
and has derivative $1+J_*>1$ there. Thus the reach is not
differentiable at $r_c$.

Consequently no calibrated solution for these data can have a
locally uniform positive continuous initial mean limit on the
entire price line. This implication does not itself construct
a calibrated solution. In particular it is not a counterexample
to uniqueness. It shows why proving continuous initial profiles
for all smooth bounded multipliers would be an invalid general
route. The argument is analytical without Lean verification.

[Initial mean brackets](INITIAL_MEAN_BRACKET.md) allow jumps and determine the bump discontinuity if the envelopes agree almost everywhere.
