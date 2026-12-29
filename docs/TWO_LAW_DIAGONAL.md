# Comparing two calibrated laws from short price increments

## 1. An identification statement before rescaling

Consider two candidate log-price solutions on $[0,T]$ with the same
target $a$, positive and bounded above and below, and the same
positive Borel multiplier $V$. Write
$$
 dX^i=-\tfrac12(\sigma^i)^2dt+\sigma^i dW^i,\qquad
 (\sigma^i_t)^2=a(t,X^i_t)V(t,X^i_t,Y^i_t)/n_i(t,X^i_t),
$$
where $n_i$ is the actual conditional mean of $V$, finite and
positive almost everywhere. Assume the same price marginal $q_t$.
The price starts at the same point. No temporal continuity is used.

Fix **one** deterministic sequence $h_k\downarrow0$. Suppose that
for each real $\theta$ and bounded continuous $\phi$, the two
expectations
$$
 E_i[\phi(X^i_t)\exp(i\theta(X^i_{t+h_k}-X^i_t)/\sqrt{h_k})]
$$
have difference tending to zero in $L^1(dt)$ on $[0,T-h_k]$.
Here the imaginary unit in the exponential is distinct from the
solution index. A countable determining set of Fourier tests in
price and rational frequencies suffices.

Then the two conditional laws of $V/n_i$ coincide for
$dt\,q_t(dx)$-almost every $(t,x)$. Suppose in addition that
their **unnormalized** conditional multiplier laws have a common
finite strictly positive upper support endpoint, or a common
strictly positive lower support endpoint, at each such section.
Either alternative may be used section by section. Then
$n_1=n_2$ almost everywhere. This support condition holds, for
example, for strictly positive joint densities on a common factor
interval with $V$ essentially bounded above there or essentially
bounded away from zero. The endpoint is taken in essential range,
so isolated exceptional values are immaterial.

If uniqueness in law for the resulting fixed conditional mean
holds in the comparison class, this gives equality on joint path
space. Indeed changing versions on a $dt\,q_t(dx)$ null set does
not affect either equation by Fubini. Conversely joint path equality
implies the increment test. Thus under these extra inputs it
suffices to identify a diagonal limit of two-date price data.

### Proof

Suppress the solution index. Calibration gives
$E\sigma_t^2=\int a(t,x)q_t(dx)$ almost everywhere. Hence $\sigma$
is in $L^2(dt\,dP)$ even if $V$ is unbounded. For a progressively
measurable version, Itô isometry gives
$$
 \int_0^{T-h} E\left|
 h^{-1/2}\int_t^{t+h}(\sigma_s-\sigma_t)dW_s\right|^2dt
 \le \frac1h\int_0^h\|\sigma(\cdot+r)-\sigma\|_2^2dr\to0
$$
by translation continuity after zero extension. The drift divided
by $\sqrt h$ costs at most $\sqrt h\|\sigma\|_2^2/2$ in integrated
absolute mean. The exponential test is Lipschitz in the increment.
Conditioning the frozen Brownian increment on the time-$t$ field
therefore yields convergence in $L^1(dt)$ to
$$
 E[\phi(X_t)\exp(-\theta^2\sigma_t^2/2)] .
$$
Equality for a countable set of price Fourier tests and uniqueness
of Fourier transforms identify the conditional Laplace transforms
of $\sigma_t^2$ simultaneously at rational frequencies off one
null set. Continuity and uniqueness of Laplace transforms identify
the conditional laws. Divide by the known positive $a(t,x)$.
A common nonzero finite endpoint scales by $1/n_i$, so the
normalized endpoints identify $n_i$.

This argument does not cover the endpoint step for full support
$(0,\infty)$, as occurs for a positive factor with $V=y$ and
positive conditional density. Scaling preserves that support.
Nor does equality of calibrated price marginals establish the
two-date test: calibration fixes only the conditional first moment
of $\sigma^2$ in this calculation.

## 2. Exact distance between two limiting arrival laws

Now impose the stronger hypotheses of
[continuous arrival paths](CONTINUOUS_ARRIVAL_PATHS.md) on both
candidates. Use a common extraction at the same prices, times and
scales with the good-date properties of both. The scalar profile
$Q$, clock $A$ and Laplace mixing law $\nu$ are shared since
the price marginals and target agree. Write $\pi_i$ for the law
of $Z_i/n_{*,i}$, and $\mathsf J_i$ for the limiting conditional
price path law on a fixed positive backward interval $[0,T']$.
Then with total variation in the supremum convention,
$$
 d_{\rm TV}(\mathsf J_1,\mathsf J_2)=d_{\rm TV}(\pi_1,\pi_2).
$$

Indeed write $\mathsf B_r$ for the centered Brownian law in clock
$rA$ and $\mathsf G_p$ for unit-noise Brownian motion in clock $A$
with drift $p$ per clock unit. The joint arrival representation is
$$
 \mathsf J_i=\int \mathsf B_r\,\pi_i(dr)
 +\int(\mathsf G_p-\mathsf B_1)\,\nu(dp).
$$
The signed second term cancels exactly. The remaining probability
kernel contracts total variation. Conversely the normalized dyadic
quadratic variation recovers $r$ under $\mathsf B_r$, and pushes
$\mathsf J_i$ to $\pi_i$. This gives the reverse inequality.

In fact equality of the two limiting displacement laws at **one**
fixed positive backward time $u$ suffices for equality of the
entire limiting price paths. Subtract their characteristic functions
to obtain
$$
 \int \exp(-\theta^2 A(u)r/2)\,(\pi_1-\pi_2)(dr).
$$
Uniqueness of Laplace transforms proves the assertion. This is
a comparison between two candidate limiting laws, with no claim
that their finite-time supports survive weak convergence. In
particular section 1 cannot be applied to these limits without
checking support endpoints anew.

Both results are reductions. The missing diagonal equality is not
deduced from (H), (L), (C). No Lean verification is claimed.
