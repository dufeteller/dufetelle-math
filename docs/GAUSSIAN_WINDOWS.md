# Local Gaussian windows for arbitrary (H)

[Spatial dissipation of the price hazard](HAZARD_TRANSFER.md) removes the spatial modulus for local convergence in Lebesgue average.

## Statement

Take the bounded real-factor setting and smooth multiplier of
[normalized tilts](NORMALIZED_TILTS.md), with arbitrary target (H).
No bound on any conditional derivative or reference score is used
for the estimate below. Fix a sign $e=\pm1$ and a compact interval
$I=[a,b]\subset(0,\infty)$. Write $X=e(X^{\rm orig}-x_0)$,
$n=E[V\mid X]$, $D=E[V^2\mid X]/n-n$. On $s\le t\le2s$ let
$\sigma=s^{3/4}$, $v=\sigma^2$ and let brackets denote expectation
under the joint law weighted by
$W=\exp(-(X-y)^2/(2v))$ and divided by $Z=E W$, for $y\in I$.
Write an overbar for uniform averaging in $(t,y)$ on this rectangle.
Then
$$
 \overline{\langle D\rangle}\le C_I s^{1/4},\qquad
 \overline{\langle |X-y|^2\rangle}\le C_I s .
$$
Thus the joint distribution of centers and sampled prices concentrates
near the diagonal while the conditional variance ratio is small
on average. This does not imply a uniform Lebesgue density lower
bound for the price mixture.

## Price estimates

Write $U=(y-X)/v$, $L=\langle U\rangle$, $m=\langle X\rangle$.
Uniformly on the rectangle $Z\ge\exp(-C_I/s)$. Indeed change the
Brownian drift so that the scalar price has deterministic drift
$y/t$ up to time $t$. The bounded inverse volatility gives a
Girsanov integrand bounded by $C_I/s$, hence the second moment
of the likelihood is at most $\exp(C_I/s)$. Under the changed
law the event $|X-y|\le C\sqrt s$ has probability at least
one half by Itô isometry. Cauchy-Schwarz transfers a lower bound
to the original probability, and on that event $W\ge e^{-Cs/v}$.
Jensen under the weighted law, or nonnegativity of its relative
entropy, now gives
$$
 \langle U^2\rangle\le 2\log(1/Z)/v\le C_I/(sv).
$$

We also have $L\ge c_I/s$ uniformly. To see this convolve the
outward price marginal with an independent centered Gaussian of
variance $v$. Its density $p_v$ is $Z/\sqrt{2\pi v}$.
By [the price tail bound](LINEAR_EXCESS.md) at levels at least
$a/2$, its upper tail at $y$ is bounded by
$Ct p_v(y)+\Pr(N(0,v)>a/2)$. The last term is absorbed by
$s p_v(y)$ using the lower bound on $Z$ and $v=o(s)$. Thus the
tail-to-density ratio is at most $r=C_I s$. Gaussian translation
and Jensen give
$$
 p_v(y+h)/p_v(y)\ge\exp(-hL-h^2/(2v)).
$$
If $L\le1/(8r)$, on $[0,2r]$ this ratio is at least
$1-1/4-1/8=5/8$ for small $s$, since $2r^2/v\to0$.
Its integral exceeds $r$, a contradiction.

Let $A=a(t,x_0+eX)$ and $k=(U^2-1/v-eU)/2$. The scalar equation
gives $\partial_t\log Z=\langle A k\rangle\ge
c\langle U^2\rangle-C/v$ by ellipticity and Young. Integrating
in time and using $Z\le1$ and the preceding lower bound gives
$\overline{\langle U^2\rangle}\le C_I/s^2$. This proves the
second assertion. Finally $\partial_y m=\operatorname{Var}_{W}(X)/v$
by direct differentiation, and $m$ stays bounded by the uniform
second moment estimate above. Thus
$\overline{\operatorname{Var}_{W}(X)}\le C_I v$ and
$\overline{\langle (U-L)^2\rangle}\le C_I/v$.

## Production without a conditional derivative

Write $f$ for the drift of $V$ and $G$ for its covariation rate
with the oriented price. Both are bounded. For $N=\langle V\rangle$
the product and quotient rules give exactly
$$
 N_t=\langle A k D\rangle+\langle A k(n-N)\rangle+
          \langle f+UG\rangle.
$$
This uses the original calibration denominator since the window
depends only on price. Replace $k$ in both terms by $L^2/2$.
The averaged absolute error costs at most
$$
 C_I\left(1/(s\sigma)+1/v+1/s\right)
$$
by Cauchy-Schwarz on $|U-L||U+L|$. The remaining covariance
is bounded in absolute value by
$C L^2\sqrt{\operatorname{Var}_{W}(X)}$ by (H). Its average
is at most
$$
 C_I\sqrt{(\sup L^2)\overline{L^2}}\sqrt v
 \le C_I s^{-3/2}.
$$
The averaged time derivative costs at most $C/s$ by boundedness
of $N$. The main term is at least $c_I\langle D\rangle/s^2$
by the lower bound on $L$. Multiplying through by $s^2$ gives
the stated first estimate. No assumption of spatial separability
or time continuity of the target enters this calculation.

## Passage to path comparison under additional spatial control

Take the solution regularity, matching initial levels and reference
score assumptions of [averaged variance](AVERAGED_VARIANCE.md),
without its wing variance test. Assume only for this upgrade that
$D(t,\cdot)$ is equicontinuous at small times on each outward ray
$l\ge a_*>0$ in the bounded coordinate $(1+l)^{-1}$.
On fixed compact intervals the window displacement estimate and
boundedness transfer the first estimate to
$\overline{D(t,y)}\to0$: split at $|X-y|=\delta<a/2$, use the
common modulus inside and $C_I s/\delta^2$ outside. If the ray
supremum exceeds $2d$, equicontinuity gives a coordinate interval
of fixed positive length where $D>d$. Even near coordinate zero
a fixed fraction of this length lies inside a fixed compact price
interval depending on $d$. Thus the slab average of the supremum
tends to zero. The averaged variance theorem applies and identifies
the original one-time and then trajectory laws. In contrast with
the integrated excess clock, this step needs no modulus of the
first conditional moment separately.

This is conditional. Removing spatial control of the variance ratio,
the reference score and strip hypotheses, and allowing unbounded
or degenerate multipliers remain open here. The accompanying Lean
statements concern algebraic steps, not the stochastic proof.
