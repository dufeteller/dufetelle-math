# The only continuous initial mean profile for an exponential factor

## Statement

Take a calibrated solution with point start $(x_0,y_0)$,
$V(y)=e^{\gamma y}$, $\gamma>0$, constant factor volatility
$\sigma>0$ and constant correlation $|\rho|<1$. The factor drift
may depend measurably on time and state with at most linear growth.
Assume (H) and suppose that the target has a positive continuous
initial profile $a_0(x)$ and the conditional mean has a positive
continuous initial profile $m_0(x)$ in the following sense:
on each compact price interval, $a(t,\cdot),m(t,\cdot)$ tend to
$a_0,m_0$ in essential supremum as $t\downarrow0$, ignoring null
sets of dates. No derivative of the conditional mean is assumed.
Write
$$
 d(x)=\int_{x_0}^x a_0(s)^{-1/2}\,ds,\qquad k=\gamma\sigma/2 .
$$
Then necessarily
$$
 m_0(x)= e^{\gamma y_0}
       [\cosh(kd(x))+\rho\sinh(kd(x))]^2 . \tag{1}
$$
In particular any two such solutions have identical limiting means.
The logarithmic slopes relative to $|d|$ in the two wings are both
$\gamma\sigma$. This is a fixed-price limit followed by a wing
limit, not a uniform-in-time estimate on an unbounded price set.

## 1. The frozen control geometry

Let
$$
 Z(x)=\int_{x_0}^x\sqrt{m_0(s)/a_0(s)}\,ds,\quad
 v=e^{\gamma y/2},\quad u=(kZ(x)-\rho v)/\sqrt{1-\rho^2}.
$$
These are coordinates for the limiting covariance only. We do
not apply Itô to the possibly only $C^1$ map $Z$. In the frozen
controlled equations an input $(h_1,h_2)$ in orthogonal Brownian
directions gives
$$
 \dot y=\sigma h_2,\qquad
 \dot Z=v(\sqrt{1-\rho^2}h_1+\rho h_2),\qquad
 (\dot u,\dot v)=kv(h_1,h_2).
$$
Consequently the length metric is $(du^2+dv^2)/(k^2v^2)$
in squared line element notation. The closed ball of radius $r$
about $(u_0,v_0)$ in the full half plane is the Euclidean disk
with center $(u_0,v_0\cosh(kr))$ and radius $v_0\sinh(kr)$.
For completeness, set
$$
 C(u,v)=1+\frac{(u-u_0)^2+(v-v_0)^2}{2vv_0}.
$$
Then $v^2|\nabla C|^2=C^2-1$. The function
$k^{-1}\operatorname{arcosh} C$ has unit metric gradient off
the pole, giving a length lower bound. Following its negative
metric gradient decreases the function at unit speed, stays in
a compact disk, and reaches the pole by continuity at the terminal
time. This proves equality and the disk formula by completing
the square.

Since $kZ=\sqrt{1-\rho^2}u+\rho v$, the largest and smallest
reachable $Z$ at cost radius $r$ are
$$
 Z_\pm(r)=\frac{v_0}{k}
   [\rho(\cosh(kr)-1)\ \pm\ \sinh(kr)] .
$$
They are strictly increasing and decreasing respectively from
zero to the corresponding infinities. If $x\ne x_0$, let $r(x)$
solve $Z(x)=Z_\pm(r(x))$ on the appropriate side. Every path to
the price level has length at least $r(x)$ by the full-plane
bound. The extremal path stays in the chart even if the global
range of $Z$ is not known: at intermediate radius $s$ its
$v$ coordinate is $v_0(\cosh(ks)\pm\rho\sinh(ks))$ and its
$Z$ coordinate is $Z_\pm(s)$. Direct differentiation shows
unit metric speed. Hence its prices lie between the start and
the level. A slightly longer path crosses the level strictly.

## 2. Excursion exponent for a weak solution

Let $E_x(T)$ be the event of reaching $x$ by time $T$.
We prove
$$
 \lim_{T\downarrow0}T\log\Pr(E_x(T))=-r(x)^2/2 . \tag{2}
$$
Only covariance convergence on compact sets is needed. The
essential bounds on price functions hold along the process for
almost all elapsed times by the calibrated price densities.
They persist under each equivalent change of probability below.

For the upper bound first stop in a large compact rectangle
centered at the start. The cost of exiting this rectangle can
be made arbitrarily large on the scale $1/T$. Indeed the
calibrated price has Gaussian maximal tails by the argument of
[necessary wing growth](NECESSARY_WING_GROWTH.md), applied with
either sign. Until exit from a square of radius $M$ the factor
drift displacement is at most $C(1+M)T$. The Brownian maximum
therefore bounds the factor exit probability by
$C\exp(-cM^2/T)$ for small $T$ and $M\ge1$.

On the rectangle use the full-plane distance composed with
$(u,v)$. It is locally Lipschitz, with gradient of norm one
in the frozen covariance almost everywhere by section 1.
Convolve on a slightly larger rectangle. For each $\delta>0$
a smooth approximation differs by at most $\delta$ and has
frozen covariance gradient norm at most $1+\delta$, by uniform
continuity of the covariance square root, the Euclidean Lipschitz
bound and Jensen. For all small $T$ its martingale part has
bracket at most $(1+2\delta)^2 T$ up to stopping. Its drift
is bounded in absolute value by a fixed constant depending on
the approximation, since on the rectangle the actual variance
and drift are bounded for small times. Reaching the level thus
requires a martingale rise of at least $r(x)-2\delta-O_\delta(T)$
or rectangle exit. The exponential maximal inequality followed
by $\delta\downarrow0$ gives the upper bound.

For the lower bound follow the explicit crossing path of radius
$r'>r(x)$ in unit rescaled time. Its deterministic controls are
bounded and have squared integral $r'^2$. Shift the orthogonal
Brownian drivers on $[0,T]$ by $h(t/T)/T$ via Girsanov.
The relative entropy of the changed law is $r'^2/(2T)$.
In rescaled time, stopped in a compact neighborhood containing
the path in its interior, the drift from the original equation
is $O(T)$ and the martingale supremum tends to zero in probability
by the $O(T)$ bracket. The controlled coefficient converges to
the frozen one in the time integral by local uniform convergence
and bounded controls. To justify convergence without Lipschitz
$m_0$, the paths up to stopping differ by a uniformly vanishing
error in probability from integrals of bounded velocities.
Along any subsequence with errors tending to zero almost surely,
compactness gives a further pathwise limit up to the limiting
stop. The limiting ODE is unique by the explicit triangular
equations for $y,Z$ and the strict increase of $Z$. An early
exit is impossible since that path stays in the interior.
Thus the crossing probability tends to one under the changed law.
Binary entropy contraction gives the lower bound $-r'^2/2$.
Send $r'$ down to $r(x)$. This proves (2).

## 3. Identifying the level and the limiting center

For comparison of excursion exponents one must not identify the
path law of the original price with the scalar calibrated diffusion.
Instead compare the terminal outward tails.

The lower-bound construction above ends strictly beyond $x$,
so the same lower bound applies to the terminal outward tail.
The terminal tail is contained in the excursion event. It therefore
has exactly exponent $-r(x)^2/2$. Apply the same one-dimensional
argument to the scalar calibrated diffusion: its frozen metric is
$|d(x)|$, the smooth distance approximation gives the upper bound
and a constant-speed crossing in $d$ gives the lower bound.
Calibration identifies the terminal laws. It follows that
$r(x)=|d(x)|$ on both sides. In particular
$$
 Z(x)=\frac{v_0}{k}
   [\sinh(kd(x))+\rho(\cosh(kd(x))-1)] .
$$
Differentiate this identity of $C^1$ functions and use the
definition of $Z$ to get (1), including at $x_0$ by continuity.

For the moving exponential comparison with $\gamma=1$, its
weighted small-time condition implies $m_0=e^{c(x)}$ by
Cauchy-Schwarz as in the no-upper-mean argument. Thus the only
possible center for the pure exponential is
$$
 c(x)=y_0+2\log[\cosh(kd(x))+\rho\sinh(kd(x))].
$$
For constant $a_0$ it has slope $\rho\sigma/\sqrt{a_0}$ at the
start and positive second derivative
$\gamma\sigma^2(1-\rho^2)/(2a_0)$ there for the generalized
center $\gamma^{-1}\log m_0$. The formula is a necessary
condition. It does not establish convergence of the means,
the reference density bounds, or equality at positive times.
This is an analytical argument without Lean verification.

[Variational initial profiles](VARIATIONAL_MEAN_TRACE.md) treat nonmonotone multipliers and exhibit a smooth obstruction to continuous traces.
