# Counting large variance peaks by variation of spatial averages

[Counting on unbounded rays](RAY_DURATION.md) gives two alternatives without a separate variance decay test at infinity.

## Statement

Take the bounded smooth-multiplier setting of [reciprocal tail](RECIPROCAL_TAIL.md),
the reference score and strip hypotheses of [peak width](PEAK_WIDTH.md),
and (H). Assume on each compact interval of either open price ray that
the first conditional moments $n(t,\cdot)$ are equicontinuous in space
for small times. No temporal equicontinuity, limiting profile, or
spatial modulus for the second moment is assumed. Then for fixed
compact $I$ in the open ray and $d>0$,
$$
 |\{t\in[s,2s]:\sup_I D(t,\cdot)>d\}|\le C_{I,d}s^2,
 \qquad D=\operatorname{Var}(V\mid X)/n .
$$
This is an alternative to [the flat cubic argument](FLAT_CUBIC.md).
It bounds the duration of peaks directly, not the squared integral.
As before, for path comparison one still needs to address escape
to infinity.

## 1. Tests with bounded time variation

Use outward coordinates and $r=sq/Q$ at $t=s\theta$. For a fixed
nonnegative smooth compactly supported price test $\psi$ of positive
integral inside the open ray, put
$$
 B_\psi(t)=\frac{\int\psi rn\,dx}{\int\psi r\,dx}.
$$
Its total variation on $[s,3s]$ is bounded independently of $s$.
Indeed the denominator is bounded below by the price tail estimate.
Its time variation is bounded by the hazard equation integrated
against $\psi$, integrating $s a r_x$ by parts and using the local
bounds for $\iint r^2$ and $\int r$. For the numerator use the exact
reciprocal-tail first moment identity. The leading nonnegative
term has bounded integral after division by $s$ by that same proof
($\iint a r^3 D=O(s)$ locally). All other terms are bounded in
absolute integral, including $s\iint r|r_x|$. The estimates hold
on $[s,3s]$ by using a larger scaled time strip. Boundedness of
$n$ gives the quotient claim. This conclusion uses no spatial
equicontinuity of $n$.

## 2. A smooth excess localized at a good time

Fix $t\in[s,2s]$ with $h(t)\le1/t$ in the notation of peak width,
and $x\in I$ with $D(t,x)>d$. On an enlarged compact subinterval
of the positive ray, the same Jensen argument as for peak width
gives
$$
 |\log q(t,z)-\log q(t,x)|\le C(1+|z-x|/t).
$$
Indeed $(\log q)_x=R((\log r_{\rm joint})_x)$ and on intervals
of lengths between $t^2$ and one the mean square of that score
is bounded by $C/t^2$. Enlarge shorter intervals to length $t^2$
and split longer ones. In particular $D(t,z)\ge d/2$ on
$[x,x+c_dt]$ by the same gradient estimate for $D$.

Set $\phi(u)=\log(1+\exp(Ku))$ and
$W(z)=\phi((z-x)/t)$ with **fixed** $x,t$ as physical time advances.
The constant $K$ is chosen sufficiently large depending on the compact
interval and the score constants. The following initial estimates
hold uniformly, with $X$ denoting outward price:
$$
 E_t W\asymp t q(t,x),\qquad
 E_t[W\exp(\eta |X-x|/t)]\le C E_t W
$$
for some $\eta>0$. Here $E_u$ denotes expectation at time $u$.
For the right half use $\phi(v)\le C(1+v)$ for $v\ge0$ and the
exponential upper price tail $Q(t,x+h)\le Ctq(t,x)e^{-ch/t}$
from [linear excess](LINEAR_EXCESS.md). On the left use
$\phi(v)\le e^{Kv}$ and the displayed log-density comparison up to
a fixed distance $\delta>0$ inside the enlarged interval. Beyond
that distance use total mass one and $q(t,x)\ge c e^{-C_I/t}$
at good times, choosing $(K-\eta)\delta>C_I+1$. The lower bound
follows by integrating on $[x,x+t]$.

Write brackets for weighting by $W/E_u W$ and $N(u)=\langle V\rangle_u$.
For $u\in[t,t+t^2]$ these weights stay localized in the sense that
$\langle e^{\eta|X-x|/t}\rangle_u\le C$. Indeed $\log\phi$ is
$K$-Lipschitz. Conditional exponential moments of
$|X_u-X_t|/t$ of every fixed order are bounded by bounded drift
and variance rates. They give the numerator upper bound and,
by Jensen applied to the negative displacement exponential,
$E_u W\ge c E_t W$. Hence spatial equicontinuity and boundedness
give uniformly on this time interval
$$
 |N(u)-n(u,x)|+\langle|n(u,X)-N(u)|^2\rangle_u=o(1).
$$
No score estimate at the later time is needed.

## 3. Persistent curvature forces an increase

Put $H(z)=\phi''((z-x)/t)$ and
$J(u)= E_u[H(V-N(u))^2]/E_u W$.
At the initial time $J(t)\ge c_d>0$ by conditional variance on
$[x,x+c_dt]$, positivity of $\phi''$ on bounded intervals and
the two-sided density comparison above.
All derivatives of $\phi$ of orders one through four are bounded
in magnitude by constants times $\phi$, directly by differentiating
the logistic function. Applying Itô to $W,WV,H,HV,HV^2$ shows
that the absolute time derivatives of their expectations are at
most $Ct^{-2} E_u W$. Linear growth is harmless by localization.
Thus $|J'|\le C/t^2$ by the quotient rule, so $J\ge c_d/2$
for $t\le u\le t+\epsilon_d t^2$ with fixed $0<\epsilon_d\le1$.

The same product rule, retaining the leading second price derivative
in the ratio for $N$, gives
$$
 2t^2 N'(u)=
 \left\langle a\,\frac H W\,(D+n-N)\right\rangle_u+O(t).
$$
All primitive coefficients here are at the current time. Since
$0\le H/W\le C$ and
$J=\langle (H/W)(nD+(n-N)^2)\rangle_u$, the leading term is
at least $cJ-o(1)$ by ellipticity and localization. It follows
that $N$ increases by at least a fixed positive amount on the
stated interval, and hence so does $n(\cdot,x)$.

## 4. Counting the increases

Choose finitely many fixed tests $\psi$ as in step 1 with small
supports covering $I$, so that for each $x\in I$ one of the
averages $B_\psi$ approximates $n(\cdot,x)$ uniformly within
one eighth of the forced increase. Spatial equicontinuity gives
this choice independently of $s$. For every good peak time
at least one such average has variation at least a fixed
$\delta_d>0$ on $[t,t+4s^2]$. By Fubini, integrating this
variation over starting times costs at most $4s^2$ times the
total variation on $[s,3s]$ for each test. The good peak times
therefore have measure $O_{I,d}(s^2)$. The bad times cost
$O(s^3)$ by the dyadic second moment of $h$. This proves the claim.

The conclusion gives vanishing slab averages of $\sup_I D$.
With the other hypotheses of [averaged variance](AVERAGED_VARIANCE.md),
it suffices additionally that the slab-averaged supremum beyond
radius $R$ tend to zero as $R\to\infty$ in limsup over small slabs.
Then the original one-time and trajectory laws agree. This note
does not establish that tail condition, the reference score bound,
or spatial equicontinuity from (H), (L), (C).
