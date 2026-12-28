# Corrected excess moments for Hölder conditional means

## Conditional theorem

Use [narrow peak counting](NARROW_PEAK.md) with the same bounded
model, strip, matching initial levels and reference score assumptions.
Keep the full target (H). On the same enlarged shells and compact
intervals replace the gradient hypothesis by
$$
 |n(t,x)-n(t,z)|\le C t^{-\gamma}|x-z|^\alpha,\qquad
 0<\alpha\le1,\quad \gamma\ge0 .
$$
Define
$$
 \beta=\alpha-\gamma(1+1/\alpha),\qquad
 B=3+2/\alpha-\alpha .
$$
If $\beta>0$ and the unrestricted exponent satisfies
$A<1+2\beta/B$, the original laws agree at each date and on
trajectory space. In particular for $\alpha=1$ the new threshold
is $A<1+(1-2\gamma)/2$. For a uniform half-Hölder modulus it
is $A<1+2/13$. Neither the modulus nor this growth restriction
is proved here under (H), (L), (C).

## Subtract the overshoot before differentiating

On $[s,3s]$ choose a constant $L=C s^{-\gamma}\ge1$ covering
the Hölder bound. At each net price $z$ in the shell this bound
relative to $z$ extends to the whole ray and the opposite side
by increasing $C$, since points outside the enlarged interval
are separated from $z$ and the multiplier is bounded.
Write $U=(X-z)_+$ in outward coordinates, $Q=\Pr(X>z)$,
$C_j=E U^j$ for $j>0$, $P=E[a\,1_{X>z}]$ and $k=P/C_2$.
The test for counting is
$$
 T=\frac{E[U^2 V]-L C_{2+\alpha}}{C_2}.
$$
By conditional expectation $T\le n(t,z)$ and
$0\le n(t,z)-T\le 2L C_{2+\alpha}/C_2\le C L s^\alpha$.
The last step follows from the original geometric tail drop
at scale $s$, as in narrow peak counting, or interpolation
between the second and third moments under the squared excess law.

The [squared excess equations](EXCESS_CLOCK.md) give
$$
 C_2'=P+O(C_1),\qquad
 (E[U^2 V])'=E[a\,1_{X>z}(n+D)]+O(C_1+C_2).
$$
The mixed covariation and drift coefficients are bounded here.
Itô applied to the twice continuously differentiable positive
part power $2+\alpha$ gives
$|C_{2+\alpha}'|\le C(C_\alpha+C_{1+\alpha})$,
using calibration for the price characteristics. Localization
and bounded characteristics justify polynomial tests. The
quotient rule therefore gives, when $Ls^\alpha\le1$,
$$
 C_2 T'\ge P(n(t,z)-T)-C L(C_\alpha+C_2).
$$
Indeed $D\ge0$, the Hölder error costs at most $CL C_\alpha$,
$T$ is bounded, and $u,u^{1+\alpha}\le u^\alpha+u^2$
for $u\ge0$. The first term is nonnegative. Subtracting the
overshoot in the numerator is essential here. A direct absolute
bound on the uncorrected denominator contribution loses a power
of radius in the Lipschitz case.

Conditional Hölder on the tail yields
$C_\alpha/C_2\le(Q/C_2)^{1-\alpha/2}\le Ck^{1-\alpha/2}$.
As before $\int_s^{3s}k\le CR^2/s$ by the scalar log clock.
Time Hölder and the endpoint bound on $T$ now give
$$
 \operatorname{Var}_{[s,3s]} T
 \le C(1+L s+L s^{\alpha/2}(R^2/s)^{1-\alpha/2})
 \le C L R^{2-\alpha}s^{\alpha-1}.
$$
This is variation in time. For $\alpha=1$ it is $O(LR)$.

## Duration and count

In the fixed-center proof of narrow peak counting replace $sL$
by $s^\alpha L$ throughout the mean approximation and its square.
Indeed the localized second displacement moment is $O(s^2)$,
so the moment of order $2\alpha$ is $O(s^{2\alpha})$ by Jensen.
The independent Itô error $O(s/R)$ is also bounded by $O(s^\alpha L)$.
Thus if $s^\alpha LR^2$ is sufficiently small, a good peak
forces an increase $c_d/R^2$ within $(s/R)^2$.
A net at spacing $c_d'(R^2 L)^{-1/\alpha}$ transfers that
increase to a corrected test with at least half the rise.
Its cardinality is at most $C_d R^{1+2/\alpha} L^{1/\alpha}$.
The same Fubini count bounds the fraction of peak starts by
$$
 C_d\left(s^2+
 R^{1+2/\alpha} L^{1/\alpha}
 L R^{2-\alpha}s^{\alpha-1} R^2 (s/R)^2/s\right)
 \le C_d(s^2+s^\beta R^B).
$$
For compact intervals the argument uses fixed constants as in
narrow peak counting. Choose $p>B/\beta$ with $p(A-1)<2$.
Then $p(\alpha-\gamma)>2$ since $B\ge4$ and
$\alpha-\gamma\ge\beta$. Both smallness requirements hold
uniformly on slabs ending before $R^{-p}$ as $R$ tends to infinity.
The same intermittent shell barrier and compact argument prove
the stated comparison.

Lean verifies the scalar derivative cancellation and selected
Lipschitz clock and counting estimates. Fractional moment analysis,
Itô identities and path comparison remain analytical.

[An outward test](OUTWARD_MEAN.md) avoids the growth threshold under alternative one-sided derivative bounds on the reference mean.
