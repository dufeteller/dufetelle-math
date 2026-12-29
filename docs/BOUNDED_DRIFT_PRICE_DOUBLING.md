# Price doubling after Lamperti with merely bounded drift

The [translation proof](LAMPERTI_PRICE_DOUBLING.md) required a
Lipschitz transformed drift. Here is a complementary result covering
an arbitrary bounded Borel drift. In particular for
$a(t,x)=k(t)\sigma(x)^2$ with $k$ bounded measurable and uniformly
positive and $\sigma$ bounded uniformly positive and Lipschitz,
no second spatial derivative is required. The price doubling input
of the median-window theorem is automatic for these targets.

## 1. A sharp Gaussian exponent with a linear error

After a deterministic clock change consider unit diffusion with
drift bounded by $M$ on a finite horizon. Write $g_t$ for the
centered Gaussian density of variance $t$. The transition density
on any interval of length $t$, with displacement $d$, lies between
$$
 g_t(d)\exp(-C-M|d|),\qquad g_t(d)\exp(C+M|d|).
 \tag{1}
$$
Here $C$ depends only on the drift bound and horizon. To verify
this, condition the Brownian Girsanov density on the endpoint.
Under the bridge, with $B$ the displacement path and $W$ a bridge
innovation Brownian motion,
$dB_u=dW_u+(d-B_u)du/(t-u)$.
The logarithm of the density is a stochastic integral against $W$
with bounded integrand, minus half its bracket, plus a drift
integral of absolute value at most
$$
 M|d|+M\int_0^t |B_u-ud/t|/(t-u)\,du .
$$
The last integral has uniformly bounded exponential moments at each
fixed parameter: use Jensen with probability density
$(t-u)^{-1/2}/(2\sqrt t)$, since
$(B_u-ud/t)/\sqrt{t-u}$ is centered Gaussian of variance $u/t$.
Jensen below and Cauchy–Schwarz with the exponential martingale above
give (1). For the conditioning, first stop the integrals before $t$,
where the bridge is absolutely continuous on the past. The bounds
also give uniform integrability for every fixed endpoint, and
integrable domination against the Gaussian endpoint law. Passing
to the limit identifies a density version. This works for bounded
Borel drifts by the same change of measure, which also gives weak
uniqueness and the deterministic-time transition property.

## 2. A short last interval cancels the linear error

Start from zero and denote the time-$t$ density by $p_t$.
Fix a center $z$, put $R=1+|z|/\sqrt t$ and $\Delta=t/(2R)$.
We claim uniform comparability of the density throughout
$|v-z|\le c\sqrt t/R$ for any fixed $c$. Split the transition
at $t-\Delta$ and use the **same** split and the same integration
region for all such $v$.

On $|u-z|\le K\sqrt t$, (1) makes the last kernels from $u$ to
any two endpoints $v,v'$ comparable. Indeed the last displacements
are bounded and
$$
 |(v-u)^2-(v'-u)^2|/(2\Delta)\le C_{K,c}.
$$
It remains to prove this region contributes at least half the
density for each endpoint. By (1) on both intervals and the lower
bound on the full transition, the outside fraction is at most
$$
 C\, E\left[
 1_{|U-z|>K\sqrt t}
 \exp(M(|U|+|v-U|+|v|))\right],
$$
where $U$ has Gaussian bridge law at $t-\Delta$ conditioned to end
at $v$. Its mean is $(1-\Delta/t)v$, within $C_c\sqrt t$ of $z$,
and variance at most $\Delta$. By Cauchy–Schwarz, the fraction is
at most $C'\exp(C'R-c_1(K-C_c)^2 R)$ for $K>C_c$, with constants
independent of $K$. Choose $K$ sufficiently large. Integrating
the comparable last kernels against the same earlier law proves
the claim, understood up to null sets. In particular the inner
and outer interval masses obey the desired doubling estimate.

## 3. Return to the calibrated marginal

By scalar identification one can use the scalar log-price SDE.
Set $F(x)=\int_{x_0}^x1/\sigma(u)\,du$. It is bi-Lipschitz
with Lipschitz derivative. Generalized Itô gives
$$
 dF(X_t)=\sqrt{k(t)}\,dW_t
 -\tfrac12 k(t)(\sigma+\sigma')(X_t)\,dt.
$$
The a.e. derivative suffices by the occupation density formula
and uniform ellipticity, or by mollifying $F$ and passing under
the occupation integral. The deterministic clock $\int_0^t k$
is comparable to $t$ and leaves a bounded drift. Bi-Lipschitz
interval distortion and Section 2 imply doubling in the original
price coordinate.

The same proof works for time-dependent $\sigma$ when the Lamperti
formula is justified and $F_t$ is uniformly bounded, for example
a smooth time dependence with uniformly bounded primitive
$\int_{x_0}^x\partial_t(1/\sigma)(t,u)du$. A bound on $\sigma_t$
alone need not give this last condition. The argument does not
resolve arbitrary measurable time dependence of the spatial shape.
The two local averaged inputs on the reference law remain.
No Lean verification is claimed.
