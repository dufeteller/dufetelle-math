# Ordinary transport with a slowly varying target in the wings

## Result and extra assumptions

Take section 2 of [polynomial price windows](POLYNOMIAL_PRICE_WINDOWS.md)
with the ordinary uniform first Wasserstein Lipschitz bound on
reference factor sections. Retain the joint point start, bounded
ellipticity, strict correlation gap, bounded drift, strip, trace and
score inputs, and the bounded Lipschitz profile with monotone
Lipschitz outer multiplier. **Delete** the strengthened hazard test.
Assume (H) and, for some finite $p\ge0$, the additional spatial bound
on both rays at large $l=|x-x_0|$,
$$
 |\partial_x a(t,x)|\le C(1+\log l)^p/l . \tag{1}
$$
This is an almost everywhere derivative bound, uniform at small
times. Then joint laws agree at every date and trajectory laws
agree. No restriction on the logarithmic production coefficient or
growing width of variance peaks is used. There is no time regularity
condition on the target. For instance
$a(t,x)=2+\beta(t)\sin(\log(1+(x-x_0)^2))$ with measurable
$|\beta|\le1$ obeys (1) with $p=0$, even though it need not approach
a spatial limit. This illustrates the target condition only.

## 1. A local scalar tail estimate

Use outward coordinates and denote by $Q_t(l)$ the price tail and
by $q_t(l)$ the corresponding density. Let $d\ge1$, $d\le l/2$.
There is a structural constant $A>2$, chosen below from global
Gaussian kernel bounds only, such that if the spatial Lipschitz
constant of the target on $[l-Ad,l+Ad]$ is at most $K/d$ at all
relevant dates, then
$$
 Q_t(l)\le C_K(t/d)\,q_t(l) . \tag{2}
$$
In this display $C_K(t/d)$ denotes multiplication by $t/d$.
Time null sets do not matter. Constants and the small-time cutoff
are independent of $l,d$.

Start at the first hit of $l-d$. For a remaining time $u\le t$
extend the target by constant continuation from the two ends of
the patch. It still satisfies the original bounds. First work
with this extension. Scale displacement from $l-d$ by $d$ and
time by $d^2$, so the threshold is one and duration $\tau=u/d^2$.
The variance in the new coordinates is uniformly elliptic with
Lipschitz constant at most $K$. The drift is $\pm d$ times half
the variance, so its bound and spatial Lipschitz constant are
$O_K(d)$, but $d\tau=u/d$ is small.

For detail, smooth in space and take a smooth increasing cutoff
$f$ rising from zero at one to one at $1+\epsilon$, $0<\epsilon<1$.
Write $\sigma,b$ for the scaled volatility and drift. The drift
perturbation identity of [upper hazard](SCALAR_UPPER_HAZARD.md)
on the entire interval gives
$$
 \tfrac12\Pr(X_\tau\ge1+\epsilon)
 \le E[f(X_\tau)\int_0^\tau\sigma\,dW]
 =E[f'(X_\tau)Z],\quad
 Z=\int_0^\tau\sigma_s^2 e^{L_s}\,ds ,
$$
$$
 L_s=\int_s^\tau(b_x-\sigma_x^2/2)\,dv+
              \int_s^\tau\sigma_x\,dW .
$$
The first bound uses $| \int b|\le C d\tau$. Split
$e^{L_s}\le e^B+e^{-(m-1)B}e^{mL_s}$ with $m=1/\tau$.
The deterministic exponential correction after the stochastic
tilt is at most $\exp(C_K/\tau)$ because $m d\tau=d\le1/\tau$
and $m^2\tau=1/\tau$. The tilted drift is bounded by $C_K/\tau$.
The short terminal smoothing estimate of
[linear excess](LINEAR_EXCESS.md) over the last $c_K\tau^2$
therefore bounds the tilted density by $C_K/\tau$ uniformly in
the tilt start. Hence the right side is at most
$$
 C e^B\tau E[f'(X_\tau)]+C_K\exp((C_K-B/2)/\tau).
$$
The probability on the left is bounded below by
$c\exp(-C/\tau)$ from the original unscaled Gaussian lower bound
over displacements between $2d$ and $3d$. Mollification can be
performed before scaling, preserving the original uniform bounds.
Choose $B$ large to absorb the exponential error. Pass through the
spatial approximation at fixed cutoff and then let $\epsilon$ tend
to zero, using continuous scalar transition densities. Undoing
the scaling gives $\widetilde Q\le C_K(u/d)\widetilde q$ for
the extended transition at the threshold.

## 2. Returning paths

The extended and actual transitions coincide until exit from the
patch. For either process the probability of exit before the horizon
is at most $C\exp(-c(A-1)^2d^2/u)$ by the bounded drift and bracket.
The contribution to the density at $l$ after exit is at most
$$
 \sup_{0<v\le u} C v^{-1/2}\exp(-c A^2d^2/v)
 \le C' u^{-1/2}\exp(-c' A^2 d^2/u)
$$
by the strong Markov property. The bounds also hold near the
threshold with slightly reduced constants in the exponents.
For the actual transition the density at $l$ is at least
$c u^{-1/2}\exp(-C d^2/u)$. Choose $A$ so the two error exponents
strictly exceed this last cost. Thus the extended density is at
most a constant times the actual one and the exit probability is
at most a constant times $u/d$ times the actual density, since
$\sqrt{d^2/u}\exp(-c''d^2/u)$ is bounded. This proves the
transition estimate for the actual process including returns.
Integrating over the first hit of $l-d$ proves (2). The hitting
representation of the density near $l$ follows by dominated
convergence from the Gaussian upper bound at distance at least
$d/2$ from the hit. A hit at the terminal instant gives no mass
near $l$.

## 3. Summing over shells

On $L/2\le l\le4L$ choose $d_L=c_0 L/(1+\log L)^p$ with
$c_0$ sufficiently small that all patches stay in $[L/4,5L]$.
For large $L$, (1) gives the patch hypothesis uniformly and
$d_L\ge1$. On bounded ranges away from zero use linear excess.
For all $l\ge L/2$ the same upper bound on $Q/q$ with constant
times $t/d_L$ holds by applying the estimate on successive shells
and eventual increase of $L/(1+\log L)^p$.

On $s\le t\le2s$ set $h=s/d_L$. The proof in polynomial price
windows now gives at each threshold in the enlarged shell
$$
 k=P/C_{\rm excess}\ge c/h^2,\quad
 N'\ge k(c v-C h),\qquad \int_s^{2s} k\,dt\le C L^2/s .
$$
Here $P=aq/2$, $v$ is reference multiplier variance and $N$ is
the excess mean of the profile mollified at scale $h$.
Indeed $Q/P=O(h)$, $C_{\rm excess}/P=O(h^2)$ and the mean
overshoot under excess weighting is $O(h)$ by the outward
geometric tail. Boundedness of $N$ therefore yields
$$
 \fint_s^{2s}v(t,x_l)\,dt
 \le C(h^2/s+h^3 L^2/s^2)
 = C s(d_L^{-2}+L^2 d_L^{-3}).
$$
A peak of any fixed height forces a fixed width by ordinary
transport. Integrating over the enlarged shell bounds the fraction
of peak dates by $C_{\rm height}s(1+\log L)^{3p}$.
Dyadic summation to any fixed polynomial radius costs
$O(s(1+|\log s|)^{3p+1})$. The remaining bounded region away
from the origin uses the same calculation with fixed $d$ and
the uniform linear excess estimate. This proves the growing
window condition and hence the trajectory comparison by the
entropy argument in polynomial price windows.

The proof also works if for every $\epsilon>0$ the derivative
is $O_\epsilon(l^{-1+\epsilon})$: for each fixed polynomial
radius $s^{-M}$ use $d_L=c_\epsilon L^{1-\epsilon}$ with
$3M\epsilon<1$. This strictly relaxes (1). Neither spatial
decay assumption is part of general (H). The other regularity
and entropy hypotheses remain additional. No Lean verification
is claimed.

[Exterior slope envelopes](EXTERIOR_SLOPE_ENVELOPES.md) permits persistent localized slopes by comparing positive excesses.
