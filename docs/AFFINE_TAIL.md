# An unbounded affine price multiplier

**Scope correction.** The [price moment obstruction](MOMENT_OBSTRUCTION.md) rules out the uniform tilted mean assumption for autonomous full-support positive factors with independent noises when the slope is uniformly positive on a time set of positive measure.

Use the positive factor interval, independent noises, price target (H),
point initial price, calibrated scalar marginal and autonomous factor
assumptions of [boundary diffusion](BOUNDARY_DIFFUSION.md). In particular
the variance may degenerate at zero. Replace the bounded multiplier by

$$
V(t,x,y)=1+k(t,x)y,\qquad 0\le k(t,x)\le K,\qquad K>0,
$$

up to an arbitrary positive common price and time scale. The slope can
be measurable. For a conditional factor law $P_i$ given price let

$$
M_i=\int V\,dP_i,\quad
H_i(y)=\int_{(y,\infty)} V\,dP_i/M_i.
$$

Assume for both laws, uniformly almost everywhere in time and price,

$$
\int_0^\infty H_i(y)\,dy\le B<\infty .
$$

For one fixed choice of the second law assume also
$K\int_0^\infty H_2^2\le 2r$ for some $0<r<1$.
A sufficient single condition is $KB<2$. The first integral is
$(\mathbb E_i[Y]+k\mathbb E_i[Y^2])/M_i$ for $k>0$ and the ordinary
mean at zero slope. **These conditional estimates are additional
hypotheses** and are not deduced from unconditional Lyapunov bounds.
The conclusion is equality of path laws in this class.

[AffineTail.lean](../LSV/Calibration/Comparison/AffineTail.lean) checks
the finite-interval primitive gain, the pointwise square estimate and
the integrated coercivity bound with its boundary term. The limiting
and stochastic arguments below are analytical.

## The section cancellation

Write $U$ for the difference of the two upper joint tails per unit price,
$S(y)=\int_y^\infty U(v)\,dv$ on the positive half-line and $D=S(0)$.
Let $J$ be the calibrated price flux tail. With $w(y)=1+Ky$,

$$
(M_1/a)J=VU+kS-kH_2D.
$$

This follows by integrating the affine multiplier and using equal price
mass, so the raw moment difference is $kD$. On $[0,T]$,

$$
2\int_0^T wUS=D^2-w(T)S(T)^2+K\int_0^T S^2 .
$$

Since $kw\le KV$, completing a square gives

$$
k w U H_2D\le r w V U^2+\frac{kK}{4r}D^2 H_2^2 .
$$

The primitive gain absorbs the second term upon integration. In particular
no smallness of the pointwise contrast is required.
For each fixed section of positive slope the second raw moments are
finite, hence $S(T)=O(1/T)$ by the integrated tail formula. For zero
slope the entire boundary contribution already vanishes. It follows that

$$
(M_1/a)\int_0^\infty w U J
\ge (1-r)\int_0^\infty w V U^2 .
$$

Below zero set $w(y)=e^{Ky}$ and extend the tails by their total masses.
Both differences vanish there for the nonlinear comparison.

For the comparison with the same fixed denominator $M$, take $H_2=0$
in the flux formula and keep the full gain $kD^2/2$. Below zero the
difference of price masses can be a nonzero number $m$. The extra
contribution to the rescaled pairing is
$(m^2+kmD)/K$. Together with the gain it is at least $m^2/(2K)$
by $k\le K$ and the square $(m+kD)^2\ge0$. This gives the required
coercivity even for different masses. The cylinder-weighted sections
are dominated by the original sections, so the moment arguments remain valid.

## Why the growing weight is allowed

The tilted mean dominates the raw mean by nonnegative covariance of
$Y$ and $1+kY$, so $1\le M_i\le1+KB$. Each decreasing tilted tail
satisfies $yH_i(y)\le B$, whence

$$
\int_0^\infty (1+Ky)H_i(y)^2\,dy\le B+KB^2 .
$$

For each positive section, $V(y)P_i((y,\infty))\le M_i H_i(y)$.
Consequently $V U$ and $J$ have weighted factor norms bounded by a
constant times $q_t(x)$, also for the dominated sections with common
denominator. These estimates justify the integrated pairing and give
the required space-time bounds after price conjugation. In particular
$kS$ is in the same weighted space by the flux formula.

Apply the proof of [boundary diffusion](BOUNDARY_DIFFUSION.md) with
$p=0$ and this new weight. The following changes address its growth.

* The dominating measure $\mu$ there satisfies
  $\int(1+|y|)\,d\mu\le (1+B)N$ by the conditional mean bound, using
  the dominating original laws in $N=2R(e^{x/2}q_t)$.
  More explicitly the inequality is an upper bound by $(1+B)N$
  even if the actual mass of the dominated measure is smaller.
* For smoothing radii at most one, $w(y)\le C_K w(v)$ on $|y-v|\le1$.
  Thus the transferred commutator loss is bounded by a constant times
  $N\int w(v)\epsilon/(d(t,v)+\epsilon)\,\mu(dv)$. It vanishes by
  dominated convergence against the finite weighted measure, then by
  domination by a multiple of $N^2$. The drift and weight derivative
  errors are bounded by $C\epsilon N^2$ in each section.
* On the positive half-line $|w'|/w=K/(1+Ky)$, so $d(w'/w)^2$ and
  $|(bw)'|/w$ remain bounded by linear growth and Lipschitz regularity.
  On the negative half-line use constant continuation of the coefficients.
  For fixed smoothing radius $|v_\epsilon(y)|\le C N/(1+y)$ for $y>2$
  by the first moment bound on $\mu$, where $v$ is the price resolvent
  of the conjugated tail. Hence the diffusion cutoff term containing
  $\chi_n' w v_\epsilon (d v_y)_\epsilon$ is bounded on the positive
  annulus after integration by $C N\int_{y>n-1}(1+y)\,\mu(dy)$,
  tending to zero. The drift cutoff term is bounded by a constant times
  the weighted square norm of $v_\epsilon$ on the escaping annulus.
  The negative end has exponential decay. To avoid any prior global
  derivative integrability assumption, retain the nonnegative dissipation
  with cutoff until dropping it in the inequality, integrating the drift
  by parts before removing the cutoff.
* Convolution converges strongly in weighted space-time $L^2$ by the
  local weight comparison and density of compactly supported continuous
  functions. This applies also at almost every terminal date.
  For the weak equation at infinity the price term is integrable since
  the normalized positive flux has total mass $a q_t$ for each original
  law, and the same domination holds for cylinder-weighted laws.

Gronwall now identifies the one-time joint laws. Fixing the common
denominator and using the unequal-mass estimate above gives equality
of cylinder laws by induction, then equality of path laws. This argument
does not cover a vanishing intercept or unrestricted conditional tails.
