# Automatic scalar score tests for nonseparable price targets

In [averaged square-root increments](AVERAGED_HELLINGER_TILT.md)
the global scalar score bound, local doubling and the scalar term
of (1) are automatic for the following class. This concerns the
scalar part only. Retain the other hypotheses of that argument,
including the regularity required for its joint entropy identities.

Use a deterministic clock $v(t)=\int_0^t k(s)ds$ with measurable
$k$ bounded above and away from zero. Write
$a(t,x)=k(t)\sigma(v(t),x)^2$, where $\sigma$ is bounded, uniformly
positive and uniformly Lipschitz in price. In clock units put
$$
 F(v,x)=\int_{x_0}^x \sigma(v,l)^{-1}dl,\qquad
 b(v,F(v,x))=F_v(v,x)-(\sigma(v,x)+\sigma_x(v,x))/2 .
$$
Assume $F_v$ bounded, $\sigma$ uniformly 1/2-Hölder in clock time,
and $b$ bounded, uniformly spatially Lipschitz and of bounded
variation in clock time in the spatial supremum norm. Use regularity
sufficient for the time-dependent Itô formula defining the transform,
for instance $F$ continuously differentiable in time and twice
continuously differentiable in price. Piecewise smooth time dependence
with continuous $F$ also works by concatenation.

For example $\sigma(v,x)=\sigma_0(x)+m(v)\varphi(x)$ works with
bounded smooth spatial functions with bounded first two derivatives,
$\varphi$ compactly supported, $m$ continuously differentiable with
derivative of bounded variation, and a uniform ellipticity gap.
Indeed $F_v$ is an integral over a fixed compact support with
integrand of bounded time variation in supremum norm, the inverse
of $F$ is uniformly time Lipschitz, and the displayed formula
then gives the claimed bounds on $b$. This includes nonseparable
shapes and does not require time continuity of $k$ for the scalar
estimate.

## 1. Endpoint estimate for additive drift

The scalar diffusion in the transformed coordinates starts at zero
and has unit noise and drift $b$. At elapsed clock time $v>0$
its density $p_v$ satisfies
$$
 |\partial_y\log p_v(y)+y/v|\le K
 \tag{1}
$$
almost everywhere, uniformly up to the fixed horizon. We give the
argument because differentiating the drift divergence directly
would introduce a second derivative of $b$.

First smooth $b$ with the same uniform bounds. Let
$U(s,z)=\int_0^z b(s,l)dl$ and $W=-(b_z+b^2)/2$. By bounded-drift
Girsanov and Itô, with a centered Brownian bridge $\beta$ of length
$v$ and $Z_s=\beta_s+sy/v$,
$$
 p_v(y)=g_v(y)e^{U(v,y)}
 E\left[L(Z)\exp\left(\int_0^v W(s,Z_s)ds\right)\right],\qquad
 L(Z)=\exp\left(-\int_0^v U_s(s,Z_s)ds\right),
$$
where $g_v$ is the centered Gaussian density of variance $v$.
The logarithm of $L$ is Lipschitz in the path supremum norm with
constant the time variation bound $K_0$. Dividing $L$ by its
value on the straight line gives a random variable between
$\exp(\pm K_0\|\beta\|_\infty)$. Thus
$\|L\|_2\le K E L$ uniformly, and the expectation in the formula
is comparable to $E L$ because $W$ is bounded.

Expand the exponential as one plus the integral from zero to $v$ of
$$
 D_s(Z)= W(s,Z_s)\exp\left(\int_0^s W(r,Z_r)dr\right).
$$
This bounded functional depends only on the path through $s$.
To differentiate $E[L D_s]$ in the endpoint, let $h_s(r)$ agree
with $r/v$ through $s$ and decrease linearly to zero at $v$.
Its bridge Cameron–Martin norm squared is $s/[v(v-s)]$.
The direction $r/v-h_s(r)$ affects only $L$ and costs at most
$K E L$. In direction $h_s$ use Gaussian integration by parts on
the whole product. Its absolute expectation derivative is at most
$\|L D_s\|_2\|h_s\|_{\rm CM}\le K E L/\sqrt{v-s}$.
Equivalently this integration by parts follows by shifting the
single Gaussian coordinate $\beta_s$, since
$h_s(r)=\mathrm{Cov}(\beta_r,\beta_s)/(v-s)$.
The singularity integrates to $2\sqrt v$. The constant term
$E L$ itself costs only $K E L$ by path Lipschitz continuity.
Taking logarithms proves (1).

For the stated drift, extend constantly at the time ends and
mollify in both variables. The uniform bounds and the time
variation bound persist. The drifts converge in time-integrated
supremum norm by bounded variation and spatial Lipschitz continuity,
so the solutions converge by synchronous coupling and Gronwall.
For each fixed $v$, the logarithms of the density ratios to $g_v$
are equi-Lipschitz by (1), and their values at zero are bounded by
normalization against $g_v$ and the Gaussian exponential moments.
Local uniform subsequential convergence identifies the limiting
density ratio by weak convergence, proving (1) in the Lipschitz
sense for the limit.

## 2. Return to price and compare dates

The scalar calibrated marginal is the scalar diffusion law by
the scalar identification step in the parent chain. Changing
variables in (1) gives the physical score
$$
 \partial_x\log q_t(x)=-\frac{F(v(t),x)}{v(t)\sigma(v(t),x)}+O(1)
$$
uniformly, including the bounded Jacobian score. This gives full
support, intrinsic local doubling by integration of the score,
and the required global bound in base units.

At fixed physical price $l=x+\sqrt t\,z$ in the outer rectangle,
$|z|\le8w$, write $v_i=v(tu_i)$ for two dates with
$u_i\in[1-5d/4,1]$. Then $v_i\asymp t$,
$|v_1-v_2|\le Ktd$, $|F(v_i,l)|\le K\sqrt t R$,
$|F(v_1,l)-F(v_2,l)|\le Ktd$ and
$|\sigma(v_1,l)-\sigma(v_2,l)|\le K\sqrt{td}$.
After multiplication by $\sqrt t$ the difference of the two
scores is bounded by
$$
 K(\sqrt t+\sqrt t\,d+Rd+R\sqrt{td})\le K_T
$$
since $d=\tau/R^2$. This proves the scalar increment test
uniformly even for arbitrarily large $R$. Only the square-root
increment term remains in (1) of the parent note.

The result does not cover arbitrary targets of (H). In particular
bounded $F_v$ and time variation of the transformed drift are
additional restrictions. The scalar calculation does not extend
the classical joint entropy chain rule to rough weak laws, or
settle unbounded or degenerate multipliers. No Lean check is claimed.
