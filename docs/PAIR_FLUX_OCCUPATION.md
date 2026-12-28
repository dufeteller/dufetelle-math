# Two-law stability of the nonlinear flux along common thresholds

## Setting and conclusion

Take two calibrated laws satisfying the hypotheses of
[threshold occupation](THRESHOLD_OCCUPATION.md), with the same
coefficients and price marginal. In each price section let $P_i$
be the conditional factor densities, $m_i=P_i(V)$,
$\sigma_i^2=P_i((V-m_i)^2)$, $D_i=\sigma_i^2/m_i$, and
$H^2=\int(\sqrt{P_1}-\sqrt{P_2})^2$. Use $0<m_*\le V\le M$.
The two calibration corrections to the price and mixed fluxes
are represented, before multiplication by the common primitive
coefficients, by
$$
 F_{i,b}=P_i[(V/m_i)^b-1],\qquad b\in\{1,1/2\}.
$$
Here the bracket means pointwise multiplication of the density.
Define $L=\sum_b\|F_{1,b}-F_{2,b}\|_{L^1(dy)}$.
There is no lower bound on the overlap of the two sections.
Then
$$
 L\le C H\sqrt{D_1+D_2},\qquad |D_1-D_2|\le M L.
 \tag{1}
$$
In particular for the **same** stopped weighted threshold process
for both laws, with $v=t-r$ and notation from threshold occupation,
$$
 E^*\exp\left(\lambda\int_0^\sigma
       k\,\frac{L^2}{H^2}(v,Z_r)\,dr\right)
 \le K\exp(c(z-l)).
 \tag{2}
$$
Set the ratio to zero when $H=0$. Constants are structural with
the same stopping conventions as in that note. Since $C,p,k$ of
the threshold construction depend only on the common price law,
there is no change-of-measure error between the two estimates.
Neither a reference score bound nor a small contrast is needed
for (1) or (2).

## Cancellation at low overlap

Write $u_i=\sqrt{P_i}$ and $\xi=\int u_1 u_2$. Centering separately
under each law gives
$$
 \xi(m_2-m_1)=
 \int u_1(u_2-u_1)(V-m_1)-\int u_2(u_1-u_2)(V-m_2).
$$
Hence $\xi|m_2-m_1|\le H(\sigma_1+\sigma_2)$.
For $f_i=(V/m_i)^b-1$ use the exact split
$$
 P_1 f_1-P_2 f_2
 =(u_1-u_2)(u_1 f_1+u_2 f_2)+u_1u_2(f_1-f_2).
$$
Uniform multiplier bounds give $|f_i|\le C|V-m_i|$ and
$|f_1-f_2|\le C|m_1-m_2|$. Cauchy-Schwarz controls the first
term in $L^1$ by $CH(\sigma_1+\sigma_2)$. The second costs
$C\xi|m_1-m_2|$, already controlled without division by $\xi$.
Finally $\int V F_{i,1}=D_i$. This proves (1), including for
mutually singular sections by using any common dominating measure.
It bounds the full correction in total variation, not simply its
restriction to the common part. It does not bound the bare mean
difference by the same expression. Two distinct point masses with
different multiplier values would contradict such an algebraic bound.

Apply (1), then Cauchy-Schwarz to the two exponential moments in
threshold occupation with sufficiently small $\lambda$ to get (2).
For example with $U=\int_0^\sigma k H^2\,dr$, the accumulated
correction satisfies the pathwise estimate
$$
 \left(\int_0^\sigma kL\,dr\right)^2
 \le U\int_0^\sigma kL^2/H^2\,dr .
$$
Thus the square of the accumulated correction divided by $U$
also has the exponential bound (2), with zero convention at zero.

## Unbounded multipliers at the section level

There is a stronger version of the algebraic part that drops both
uniform bounds on $V$. For any common nonnegative measurable $V$
with finite second moments and $0<m_i<\infty$ put $r_i=\sigma_i/m_i$.
Then
$
 L\le 6 H(r_1+r_2).
$
Indeed $|s^b-1|\le|s-1|$ for both exponents and $s\ge0$, so
the first term of the split costs at most $H(r_1+r_2)$ for each
exponent. Relabel to have $m_1\le m_2$. The remaining cost is
$
 [1-(m_1/m_2)^b]\int u_1u_2(V/m_1)^b .
$
The integral is at most $\xi+H r_1$: for $b=1$ insert
$u_2=u_1+(u_2-u_1)$ in the centered term and use Cauchy-Schwarz.
For $b=1/2$ use $\sqrt{s}\le(1+s)/2$.
The prefactor is at most $1-m_1/m_2$, so centering gives the bound
$H(r_1+r_2)+H r_1$ on this cost. Summing proves the claim.
No inverse moment of $V$ is used. Even the conditional means need
not be uniformly separated from zero across sections.

This extension concerns only $L$. The estimate $|D_1-D_2|\le ML$
uses bounded $V$, and (2) requires occupation control of the
relative variances $r_i^2$ in the unbounded setting. Neither is
asserted there.

## A difference estimate for the weighted means

Let $N_i=B_i/C$ be the normalized harmonic excess means and
$J_i$ the drift and covariation remainders in threshold occupation.
Write
$$
 \overline H(v,z)=
 \frac{\int_{x>z}(\phi'(x-z)+\phi(x-z))q(v,x)H(v,x)\,dx}
      {C(v,z)(1+p(v,z))}.
$$
This is an average. The payoff vanishes below the threshold.
At fixed price the primitive terms in the drift of $V$ and its
covariation with price are bounded functions of the factor and
Lipschitz in $m_i$ on the fixed positive interval. Indeed the
mean enters only through inverse and inverse square root factors.
Since $\int |P_1-P_2|\le2H$ and $|m_1-m_2|\le 2MH$,
$$
 |J_1-J_2|/C\le C_0(1+p)\overline H .
$$
Here $C_0$ is a constant, whereas $C$ denotes harmonic excess.
Subtract the two reverse drift equations and take expectations.
By (1), (2) and the displacement estimate for $\int p$,
$$
 \begin{aligned}
 |(N_1-N_2)(t,z)|\le{}&
 E^*|(N_1-N_2)(t-\sigma,Z_\sigma)|\\
 &+C_1\sqrt{1+z-l}
 \left(E^*\int_0^\sigma
 [kH^2+(1+p)\overline H^2](v,Z_r)\,dr\right)^{1/2}.
 \end{aligned}
$$
Indeed use Cauchy-Schwarz on the product of path measure and
elapsed time, and Jensen on (2). The localized martingale terms
pass to expectations by boundedness of the normalized means and
integrability of the drift from the single-law bounds. The
estimate is understood as vacuous if the right side is infinite.

## Remaining gap

The estimate takes a difference of conditional laws as input and
bounds a difference of normalized excess means. The reverse bound
does not follow by algebra. Conditional laws may differ even at
equal means. Furthermore the stopped boundary term is not fixed by
the initial data. To conclude nonlinear uniqueness one still needs
an estimate closing the evolution of the law difference with this
flux control. The calculation is analytical and is not certified
in Lean. It does not cover unbounded multipliers.

[A bounded transform of the multiplier](BOUNDED_FLUX_TEST.md) gives exponential occupation for unbounded multipliers with a weighted Hellinger metric.
