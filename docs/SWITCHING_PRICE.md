# Marginal cancellation through repeated switches of the spatial profile

## Conditional theorem

Retain the bounded joint model, positive-strip regularity,
matched finite initial levels, reference joint exponential score
and conditional reference score assumptions of
[marginal cancellation](PRICE_SCORE_CANCEL.md). Drop its scalar
time derivative test. Assume the target on each piece of a time
partition is $\alpha_j(t)\sigma_j(x)^2$, with uniform positive
lower and finite upper bounds, measurable time factors and
uniform spatial Lipschitz bounds on the profiles. Switches are
locally finite away from zero. The following condition suffices.

For almost every small $t$, some terminal portion of $[0,t]$
consists of at most $N$ pieces, the first having length at least
$c t^\gamma$, with fixed $N,c>0$ and $1\le\gamma<2$.
There is no lower bound on the lengths of the subsequent pieces.
The target can be arbitrary under (H) before this terminal portion.
Keep $\int_t^{t_*}K^2=o(1/t)$ for the conditional reference scores.

Then the original one-time and trajectory laws agree. For
example arbitrary uniformly Lipschitz elliptic profiles can be
chosen independently on successive dyadic intervals accumulating
at zero. The previous full interval and the current partial
interval suffice. Another example is switching at $t_j=j^{-p}$
with $p>1$: the preceding interval has length comparable to
$t^{1+1/p}$. Neither example requires convergence of the profiles
at zero. The condition still excludes unrestricted measurable
switching.

## Terminal chain

Use $n\le N$ links, $x_n=x$ the terminal price, $x_0$ here the
random starting price of the terminal portion. Let $\mu$ be
its actual law. Define
$$
 u_j=\int_{\text{piece }j}\alpha_j,\quad
 z_j'=1/\sigma_j,\quad
 g_j=(z_j(x_j)-z_j(x_{j-1}))/u_j .
$$
Thus $u_1\ge c' t^\gamma$ and all $u_j\le Ct$. Let $p_j$
be the transition densities in price coordinates. At fixed $x$
use brackets for the probability obtained by normalizing
$\mu(dx_0)\prod_j p_j(x_{j-1},x_j)\,dx_1\cdots dx_{n-1}$.
Its normalizer is $q(t,x)$.

The [Lipschitz bridge estimate](LIPSCHITZ_BRIDGE.md) gives
$$
 \partial_{x_j}\log p_j=-g_j/\sigma_j(x_j)+e_j^+,\qquad
 \partial_{x_{j-1}}\log p_j=g_j/\sigma_j(x_{j-1})+e_j^-,
 \quad |e_j^\pm|\le C(1+\sqrt{u_j}|g_j|).
 \tag{1}
$$
The first formula follows by adding bounded Jacobian terms.
For the second, interchange endpoints in Lamperti coordinates:
the bridge representation has symmetric potential integral
under time reversal and only the primitive prefactor changes,
with bounded logarithmic derivative. Apply the first formula
to the reversed endpoints. These statements hold for weak
spatial derivatives by smoothing the profiles.

## Simultaneous displacements and a uniform short-link estimate

For the full chain set $v_n=1$ and recursively
$v_{i-1}=v_i\sigma_i(x_{i-1})/\sigma_i(x_i)$ down to $v_1$.
Do not displace $x_0$. Write $\mathcal V=\sum_{i=1}^n v_i\partial_{x_i}$.
The velocities, their reciprocals and first weak derivatives
are bounded by constants depending on $N$ and the uniform
profile bounds. For every $i\ge2$,
$\mathcal V(z_i(x_i)-z_i(x_{i-1}))=0$.
Put
$$
 L=-v_1g_1/\sigma_1(x_1),\qquad
 B_*=1+\sum_{i=1}^n\sqrt{u_i}|g_i|.
$$
Integrating by parts in the internal endpoints gives for any
test $f$ of the chain
$$
 \partial_x(q\langle f\rangle)
 =q\langle\mathcal V f+f(L+E_*)\rangle,\qquad |E_*|\le C_N B_* .
 \tag{2}
$$
Indeed the logarithmic derivative along $\mathcal V$ of the
product of transition densities has only the displayed first
link leading term by (1). The extra divergence is
$\sum_{i<n}\partial_{x_i}v_i$.

One must not bound the final score by $u_n^{-1/2}$ at a switch.
Instead, for each $2\le j\le n$, use an internal vector field
moving only $x_1,\ldots,x_{j-1}$. Start with velocity
$\sigma_j(x_{j-1})$ at $j-1$ and propagate it backwards by
the same recursion. Its derivative of $g_j$ is $-1/u_j$.
Its logarithmic density derivative plus divergence is
$g_j+O_N(|L|+B_*)$, because the middle link displacements cancel.
Integrating the divergence against $g_j$ gives
$$
 \langle g_j^2\rangle\le 2/u_j+
 C_N\langle L^2+B_*^2\rangle .
$$
Multiply by $u_j$ and sum. Since $|g_1|\le C_N|L|$,
$B_*^2\le C_N(1+\sum u_i g_i^2)$ and $\sum u_i\le Ct$,
absorption for small $t$ gives
$$
 \langle B_*^2\rangle\le C_N(1+t\langle L^2\rangle). \tag{3}
$$
This avoids any comparison of successive time lengths.

For fixed links these integrations are justified by spatial
cutoffs and the Gaussian upper bounds of the bridge formula.
The identities first hold weakly on compact terminal intervals.
All internal polynomial moments there are finite since the
starting law has Gaussian tails by bounded scalar characteristics.
For growth in terminal price one can bound the conditional
second moment of $g_1$ by splitting at $|g_1|=C_t(1+|x|)$.
The numerator beyond this cutoff has a Gaussian tail in $g_1$
from the first transition (retain half its Gaussian exponent
and integrate the remaining normalized Gaussian bounds).
The denominator has a Gaussian lower bound by integrating the
chain over a bounded starting set of positive mass and intermediate
endpoints near straight interpolation. Equivalently use the
scalar lower bound from the retained reference score hypothesis.
For strip integration uniformly near switches, the numerator
bound uses $u_1$ bounded below on the strip and the other
normalized Gaussian bounds each have uniformly bounded integral
in the starting variable. A uniform lower bound also follows
directly by convolving the lower Gaussian bounds with variances
proportional to $u_i$ and using $\sum u_i\ge u_1$.

## The positive variance absorbs the score error

Let $G=\langle L\rangle$ and $V_L=\langle(L-G)^2\rangle$.
By (2) and (3), writing $F=1+\partial_x\log(aq)$,
$$
 |F-G|^2\le C_N[1+t(G^2+V_L)] .
$$
Also
$$
 G_x=\langle\mathcal V L\rangle+V_L+
       \operatorname{Cov}(L,E_*).
$$
The first term is bounded below by
$-C_N/u_1-C_N\langle|L|\rangle$ by differentiating the first
link only. Cauchy-Schwarz, (3) and Young thus give, for sufficiently
small $t$,
$$
 G_x\ge V_L/2-G^2/4-C_N t^{-\gamma}.
 \tag{4}
$$
For instance the covariance costs $V_L/4+C_N(1+t\langle L^2\rangle)$,
and the linear moment costs at most $\langle L^2\rangle/8+C_N$.
The variance in (4) must be retained.

Apply the calculation of [the weak spatial price test](WEAK_PRICE_TEST.md)
with this $G$ and $J=F-G$. In the integration by parts of
$\int aqG\partial_x\Phi$, (4) now gives a negative multiple of
$\int q(G^2+V_L)\Phi$, up to costs
$C\int qJ^2\Phi+C_N t^{-\gamma}E$. All other terms are bounded
exactly as in that calculation. The bound on $|F-G|^2$ absorbs
every fixed multiple of the error for sufficiently small $t$.
One obtains $2E'\le C_N(K^2+t^{-\gamma})E$. Since
$\gamma<2$, the backward integral is $o(1/t)$ and the same
initial-atom contradiction applies. Positive-strip comparison
and continuity yield the trajectory conclusion.

This proof is analytical and not Lean-certified. The joint
regularity and score assumptions, bounded multiplier and
terminal time structure have not been deduced from (H), (L), (C).

[Scalar curvature](SCALAR_CURVATURE.md) removes the restriction on temporal switching under stronger spatial assumptions.
