# Price doubling for jointly Lipschitz volatility shapes

Let $a(t,x)=k(t)\sigma(t,x)^2$, with $k$ measurable, $\sigma$
jointly Lipschitz in time and space, both bounded above and uniformly
positive. Then the calibrated price law satisfies the local doubling
required in [median entrance](MEDIAN_WINDOW_ENTRANCE.md). In particular
one may take $k=1$ for any bounded uniformly positive jointly Lipschitz
target $a$. No boundedness of the temporal derivative of the Lamperti
primitive is needed.

## 1. Additive noise with a split drift

First work in deterministic variance time, from zero, with unit noise
and drift $b=b_0+b_1$ measurable in time, where
$|b_0(t,0)|+\mathrm{Lip}_x b_0(t,\cdot)+\|b_1(t,\cdot)\|_\infty\le L$.
It suffices to prove estimates for spatially smooth drifts with finite
Lipschitz constants, keeping all estimates independent of derivatives
of $b_1$. Fix $0<t\le T$, center $z$, $R=1+|z|/\sqrt t$.
We compare the terminal density throughout $|v-z|\le c\sqrt t/R$.

Take $\Delta=\epsilon t/R$, $u=t-\Delta$, $\epsilon\le1/2$ to
be fixed small. Partition the earlier state line into intervals
$I_j=z+\sqrt t[j-1/2,j+1/2)$ for integers $j$; let $p_j$ be
their probabilities at time $u$. We claim
$$
 p_0\ge e^{-C R^2},\qquad
 p_j\le p_0 e^{C(1+|j|)R}. \tag{1}
$$
Indeed translating a trajectory linearly from zero to displacement
$d$ by time $u$ costs Girsanov energy at most
$C_T(1+d^2/t)$ because the drift difference is at most
$L|d|+2L$. The event estimate of
[terminal translations](LAMPERTI_PRICE_DOUBLING.md) therefore applies.
The interval centered at zero of width $\sqrt t$ has mass bounded
below uniformly: on paths confined to $[-\sqrt t,\sqrt t]$
the drift is bounded, and Brownian confinement with endpoint inside
the central half-width has positive uniform probability by scaling.
Stop the drift at that boundary and use Cauchy–Schwarz to transfer
this bound. Translating back from $I_0$ with Hölder exponent two
gives the first inequality. Translating $I_0$ by $j\sqrt t$ with
the optimized exponent gives the second. Constants are uniform
over $\epsilon\le1/2$.

## 2. Last interval kernel

Subtract the deterministic displacement
$D_s=\int_u^{u+s}b_0(l,z)dl$, $0\le s\le\Delta$.
Then $\sup|D_s|\le C_T\sqrt t$ by the choice of $\Delta$.
In the shifted coordinate the remaining drift $B(s,w)$ satisfies
$|B(s,w)|\le C_T(1+|w-z|)$. For starting point $w$ and terminal
$v$ as above write $d=v-D_\Delta-w$ and $H=1+|w-z|$.
For sufficiently small $\epsilon$ the original transition kernel
satisfies
$$
 e^{-C H^2}g_\Delta(d)\le p(u,w;t,v)\le e^{C H^2}g_\Delta(d)
 \tag{2}
$$
with the unit Gaussian kernel of variance $\Delta$.
Here is the bridge justification for the unbounded residual drift.
Novikov on the short interval follows from the linear growth
bound and Gaussian Brownian supremum tails for small $\Delta$.
Under the bridge the path is $w+sd/\Delta+\sqrt\Delta\,\beta_{s/\Delta}$
with $\beta$ a standard unit bridge. Put
$M=\sup|\beta|$, $N=\int_0^1|\beta_r|/(1-r)dr$.
Both have a finite small exponential square moment: for $M$
use the Brownian representation $\beta_r=W_r-rW_1$ in law,
and for $N$ apply Jensen with density $1/(2\sqrt{1-r})$.
The stochastic integral against the bridge innovation has bracket
at most $C\Delta(H^2+\Delta M^2)$. The absolute bridge drift
integral is bounded by
$$
 C(H+\sqrt\Delta M)(|d|+\sqrt\Delta N)
 \le C'(H^2+\Delta(M^2+N^2)).
$$
We used $|d|\le C_T H$. Jensen below and Cauchy–Schwarz with
the exponential martingale at twice the integrand above give (2)
for small $\Delta$. As in [bounded drift bridges](BOUNDED_DRIFT_PRICE_DOUBLING.md),
first stop before the endpoint. The same estimates at twice the
exponent give uniform integrability for each fixed endpoint.
To identify the kernel one may test against bounded functions
supported on the displayed terminal interval, where the bounds
are uniform in the endpoint for fixed $w$. The unconditioned
exponential is a true martingale up to the endpoint by Novikov.
All bounds are for density versions almost everywhere.

## 3. Compare nearby endpoints with the same prior

On $I_0$, (2) gives a full density lower bound
$c_0p_0\Delta^{-1/2}\exp(-C_0 R/\epsilon)$.
For $|j|$ larger than a fixed constant, $|d|\ge |j|\sqrt t/2$
on $I_j$. Thus the contribution from that interval is bounded by
$$
 C p_0\Delta^{-1/2}
 \exp\{C(1+|j|)R+C(1+j^2 t)-j^2 R/(8\epsilon)\}.
$$
Choose $\epsilon$ sufficiently small depending on $T,L,c$ to
absorb the quadratic positive term, then choose a fixed $J$ large
so the sum over $|j|>J$ is less than half the preceding lower
bound for all $R\ge1$. On the remaining finitely many intervals
$H$ is bounded, and changing $v$ by at most $2c\sqrt t/R$
changes the Gaussian exponent by at most $C_J t/(R\Delta)$,
a fixed constant. Hence (2) compares the kernels for the two
endpoints by a uniform factor. Integrating against the same
earlier law and restoring the discarded tails proves comparability.

## 4. Apply to a time-dependent price target

First smooth $\sigma$ in both variables after constant extension
at time endpoints. The ellipticity and first Lipschitz bounds
are uniform. For each smooth approximation the scalar marginal
SDE under $F(t,x)=\int_{x_0}^x1/\sigma(t,l)\,dl$ and clock
$\int_0^t k$ has unit noise and drift
$$
 b_0=F_t(t,F^{-1}(t,z))/k(t),\qquad
 b_1=-(\sigma+\sigma_x)(t,F^{-1}(t,z))/2
$$
with $t$ evaluated at inverse clock time. The first term vanishes
at zero and is uniformly Lipschitz since $\partial_xF_t=-\sigma_t/\sigma^2$.
The second is uniformly bounded independently of second derivatives.
The clock and bi-Lipschitz distortion transfer the comparison to
the desired doubling for $h\le c\sqrt t/(1+|x-x_0|/\sqrt t)$.
Changing to the equivalent square-root definition of $R$ only
changes the constant.

Synchronous scalar SDE stability gives weak convergence at each
date as the mollification is removed. To avoid endpoint atom issues,
bound the limiting mass of the open interval of radius $5h/4$
by the liminf of approximating masses, apply their doubling twice
down to radius $5h/16$, then bound the limsup by the limiting
closed mass of radius $h/2$. Use the estimates with an enlarged
fixed radius constant. Scalar identification from the one-sided
entrance argument transfers the result to the calibrated price law.

This removes the second spatial derivative while retaining a time
Lipschitz assumption on the spatial shape. The two reference-law
window estimates remain additional inputs. No Lean check is claimed.
