# Price doubling for spatially Lipschitz shapes of bounded time variation

Let $a(t,x)=k(t)\sigma(t,x)^2$, both factors bounded and uniformly
positive, $k$ measurable. Suppose $\sigma$ is uniformly Lipschitz
in space and has bounded variation in time in the supremum norm
over space. Then the scalar local doubling input of
[median entrance](MEDIAN_WINDOW_ENTRANCE.md) is automatic.
Time jumps and singular continuous variation are allowed. Variation
in the uniform norm is stronger than a bound on the variations
at individual spatial points.

## 1. A base kernel with only integrated spatial Lipschitz cost

On any interval of length $d\le T$ consider unit additive noise with
drift $b_0(t,z)$ vanishing at zero and
$\int\mathrm{Lip}(b_0(t,\cdot))dt\le L$. Work first with smooth
space dependence. Let $m$ be the terminal deterministic flow from
the initial state $w$. Constants below depend on $L,T$ and the
bound on the perturbation introduced later, not on peak drift slopes.

Condition on the centered Brownian bridge, writing the driving
path as $\beta_s+(s/d)G$ with $G$ independent normal of variance
$d$. The terminal state is an increasing function of $G$, with
derivative
$$
 d^{-1}\int_0^d \exp\left(\int_s^d
   \partial_z b_0(l,Z_l)dl\right)ds\in[e^{-L},e^L].
$$
This follows by differentiating the additive integral equation.
The map is onto and its value at zero differs from $m$ by at most
$e^L\|\beta\|_\infty$ by Grönwall. Write $g_v$ for the inverse
at endpoint $v$, and $p_0(w,v)$ for the transition density.
Change of variables gives
$$
 p_0(w,v)\asymp d^{-1/2}E_\beta e^{-g_v^2/(2d)} .
$$
It follows that, with $D=|v-m|/\sqrt d$,
$$
 c e^{-C D^2}\le\sqrt d\,p_0(w,v)\le C e^{-cD^2}.
$$
For the lower bound restrict the bridge to a fixed multiple of
$\sqrt d$ in supremum norm. For the upper bound split according
to whether $e^L\|\beta\|_\infty>|v-m|/2$ and use the Gaussian
bridge tail.

There is also a local ratio bound. Under the bridge probability
tilted by $e^{-g_v^2/(2d)}$ the mean of $|g_v|/\sqrt d$ is at
most $C(1+D)$, by integrating the tail
$\min(1,C e^{C D^2-u^2/2})$. Since
$|g_{v'}-g_v|\le e^L|v'-v|$, Jensen gives, with $h=|v'-v|/\sqrt d$,
$$
 p_0(w,v')\ge c p_0(w,v)\exp[-C(h(1+D)+h^2)] .
$$
Interchanging endpoints gives the upper ratio bound too.

## 2. A bounded perturbation costs only a linear exponent

Add a bounded drift $b_1$ and write $p$ for the resulting kernel.
Under the base law let $M=\int b_1(s,Z_s)dW_s$. We show
$$
 e^{-C(1+|v-m|)}\le p(w,v)/p_0(w,v)
 \le e^{C(1+|v-m|)}. \tag{1}
$$
Condition on the base endpoint $v$. For increments $M_n$ on
$[d(1-2^{-n}),d(1-2^{-n-1})]$, $n\ge0$, the conditional probability
of any event through the right endpoint is bounded by its
unconditional probability times $C2^{n/2}e^{C D^2}$: use the
remaining transition density upper bound and the full lower bound.
The unconditional exponential martingale tail for $M_n$ therefore
gives
$$
 \mathbb P(|M_n|>u\sqrt d\,2^{-n/4}\mid Z_d=v)
 \le C2^{n/2}\exp(CD^2-cu^2 2^{n/2}).
$$
For $u\ge C_1(1+D)$ the sum is bounded by $C e^{-c'u^2}$.
Since the thresholds are summable, $|M|/\sqrt d$ has the same
tail up to fixed rescaling above that cutoff. The series represents
$M$ almost surely, hence also conditionally for almost every endpoint.
Thus the conditional first absolute moment is at most
$C\sqrt d(1+D)$ and the conditional expectation of $e^{|M|}$
is at most $\exp(C_T(1+|v-m|))$. Girsanov, bounded bracket and
Jensen prove (1). In particular the perturbed kernel retains two-sided
Gaussian bounds about the deterministic flow, with changed constants.

## 3. The last interval follows the deterministic flow

Start from zero and fix terminal time $t$, center $z$ and
$R=1+|z|/\sqrt t$. Use last interval length $\Delta=t/(2R)$.
Let $w_*$ flow deterministically to $z$ on that interval.
The flow and inverse have Lipschitz constants at most $e^L$,
so $|w_*|\le e^L|z|$. Partition the earlier line into intervals
$I_j$ of width $\sqrt t$ centered at $w_*+j\sqrt t$.
Write $P_j$ for their masses at $t-\Delta$.
Applying the base ratio bound and (1) on that earlier interval,
whose deterministic flow from zero stays zero, gives
$$
 P_j/P_0\le C\exp(C[(1+|j|)R+j^2]).
$$
Indeed compare each point of $I_j$ with its translate in $I_0$.

For terminal $|v-z|\le c_0\sqrt t/R$, the $I_0$ contribution
is at least $c P_0\Delta^{-1/2}e^{-C R}$ by the lower kernel bound.
For large $|j|$ the last deterministic endpoint from $I_j$ has
distance at least $c|j|\sqrt t$ from $v$ by the inverse Lipschitz
bound. Thus the corresponding contribution is at most
$$
 C P_0\Delta^{-1/2}
 \exp(C[(1+|j|)R+j^2]-c j^2 R).
$$
For $R$ above a fixed constant the $j^2$ error is absorbed.
Taking a sufficiently large fixed cutoff on $|j|$ makes the sum
of discarded contributions less than half the lower bound.
On retained intervals the last deterministic displacement to $v$
is $O(\sqrt t)$, so (1) costs a constant and the base ratio bound
costs a constant since $D=O(\sqrt R)$ and $h=O(1/\sqrt R)$.
Integrate against the same earlier law. For bounded $R$ the full
Gaussian bounds already give comparability. This proves local
density comparison up to null sets, hence doubling.

## 4. Uniform approximation of the target

Smooth the volatility shape in time and space after constant
extension at the time endpoints. Positivity, spatial Lipschitz
bounds and $\int\|\partial_t\sigma\|_\infty dt$ are uniform, the
last by convolution of the variation measure. In the Lamperti
coordinate $F(t,x)=\int_{x_0}^x1/\sigma(t,l)\,dl$ and deterministic
clock $\int_0^t k$, the split drift is exactly that of
[the split-drift proof](SPLIT_DRIFT_PRICE_DOUBLING.md).
The integrated spatial Lipschitz cost of $F_t/k$ in transformed
coordinates and clock time is bounded by
$C\int\|\partial_t\sigma\|_\infty dt$. The remaining term is
uniformly bounded by the first spatial derivative bound.
Consequently all doubling constants are uniform. The time-smoothed
shapes converge in integrated squared supremum norm by bounded
variation and boundedness; space smoothing converges uniformly.
Scalar SDE stability and the enlarged-open-interval argument of the
linked proof pass doubling to the limit. No stochastic change of
variables across a jump is required.

This is a scalar marginal result. The two local reference-law
estimates remain additional assumptions for nonlinear uniqueness.
It does not treat an arbitrary measurable change of spatial shape.
No Lean verification is claimed.
