# Three variance levels rule out a common quadratic flux metric

This is an obstruction to a proof strategy, **not to uniqueness**.
It concerns the sign of a section pairing for arbitrary input laws.
It does not establish that the offending laws are solutions of the
forward equation. It already applies to a bounded smooth multiplier.

The [three-level metric classification](THREE_LEVEL_METRIC.md) gives the sharp uniform threshold for triples and an extension to narrow bands.

## Exact certificate

Take three levels $V=(1,9,81)$ and let
$\Phi(P)_i=V_iP_i/\sum_j V_jP_j$ for a probability vector $P$.
Differences have zero total mass, so use the first and last coordinates.
Write $B_G(P,Q)=(P-Q)^\top G(\Phi(P)-\Phi(Q))$ in these coordinates,
with $G$ symmetric and entries $A,B,C$ in upper triangular order.

Divide each row's two triples by the common mass to obtain probabilities.

| Row | First triple | Second triple | Mass | First raw moment | Coefficient |
|---|---|---|---:|---:|---:|
| 1 | (62453,6,2) | (62451,9,1) | 62461 | 62669 | 63 |
| 2 | (79,10,772) | (81,9,771) | 861 | 62701 | 1080 |
| 3 | (72,6947,2) | (81,6939,1) | 7021 | 62757 | 26 |

Let $s_i,m_i,c_i$ be the last three columns. Exact rational arithmetic gives

$$
\sum_{i=1}^3 c_i\,773\,s_i m_i B_G(P_i,Q_i)
=-54306 A-88515 C .
$$

Thus every positive definite metric has a strictly negative witness.
The same conclusion holds when both diagonal entries are positive,
irrespective of the cross term. The factor 773 comes from the tilted
second probabilities, which are permutations of $(771,1,1)/773$.
This certificate does not identify a sharp contrast threshold.

For $P_t=Q+t(P-Q)$ the normalized tilt difference is exactly
$t\,M(P)(\Phi(P)-\Phi(Q))/M(P_t)$ with $M$ the mean of $V$.
Consequently

$$
B_G(P_t,Q)=t^2\frac{M(P)}{M(P_t)}B_G(P,Q).
$$

All entries are strictly positive initially, so a negative witness
persists for small nonzero $t$ of either sign. Differentiability or
smallness of the difference alone cannot repair the sign.

[ThreeLevel.lean](../LSV/Calibration/Comparison/ThreeLevel.lean)
checks positivity of raw triples, the certificate, the contradiction
for any fixed metric and the chord identity. The realizations below
are analytical.

## A smooth realization within the coefficient regime

Choose a bounded positive smooth function on the real factor line
with three disjoint open plateaus at levels 1, 9 and 81. Use smooth
nonnegative unit-mass bumps $f_1,f_2,f_3$ supported compactly inside the
respective plateaus. Probability mixtures of these bumps are carried
by the exact normalized tilt to mixtures of the same bumps with weights
$\Phi(P)$. Every fixed symmetric positive definite quadratic form on
their zero-mass span restricts to a matrix $G$ in the basis
$f_1-f_2,f_3-f_2$. The same holds for any injective linear primitive
transform followed by such a form, including fixed nonlocal corrections.
No continuity assumption is needed on this finite span.

These plateaus are compatible with the general coefficient hypotheses.
For instance take constant target one, zero correlation, unit factor
diffusion and drift $-y$. Use potential and rate function
$U=R=1+y^2$ in (L). The drift expression including $R$ is $2-y^2$.
The exponential majorant is Gaussian and the derivative envelope is
polynomial. One may take growth exponent $3/2$ and upper endpoint 2
in (C). The variance ratios are bounded by 81, the gap is one, the
normalized price derivative and mixed derivative vanish, and the squared
drift is bounded by $R$. The normalization is bounded and the initial
factor can have the stationary Gaussian law at point initial price.
The example only places the coefficients in the admissible class.

## Preserving both marginals and controlling derivatives

Fix a positive date, the Gaussian log-price density $q$ of the target
and the stationary Gaussian factor density $\gamma$ of the example.
For a fixed form assume additionally continuity on the smooth densities
used below, for example a bounded bilinear form on $L^2(dy)$.
Choose the negative row and write $P,Q$ also for its bump mixtures.
Use $Q_\epsilon=(1-\epsilon)Q+\epsilon\gamma$ and direction $D=P-Q$.
For small fixed $\epsilon>0$ the linearized pairing at $Q_\epsilon$
in direction $D$ stays strictly negative by continuity. Indeed the
derivative of the tilt at a density $F$ is
$(VD-\Phi(F)\int VD)/M(F)$. The exact chord formula then gives an
upper bound $-c t^2$ for the pairing of $Q_\epsilon+tD$ with
$Q_\epsilon$ for all sufficiently small $|t|$.

Choose a smooth price cutoff $\chi$ in $[0,1]$ equal to one on a small
interval and supported on a slightly larger interval. Make
$\alpha=\int q\chi$ so small that
$F=(\gamma-\alpha Q_\epsilon)/(1-\alpha)$ is strictly positive.
This is possible since $Q_\epsilon/\gamma$ is bounded.
The conditional density $F_x=\chi(x)Q_\epsilon+(1-\chi(x))F$ has
factor marginal $\gamma$ after averaging against $q$.
For a nonzero smooth test $\psi$ compactly supported where $\chi=1$, put

$$
t_n(x)=n^{-3}q(x)^{-1}\partial_x(\psi(x)\sin(nx)).
$$

Compare $q F_x$ with $q(F_x+t_n D)$. Both are smooth positive densities
for large $n$, have the same price marginal, and have factor marginal
$\gamma$ since $\int q t_n=0$. Their difference tends to zero in
first-order Sobolev norm. On the compact perturbation region the baseline
is bounded below, so first derivative Fisher costs remain bounded too.
The section pairing integrated with the price energy weight is at most

$$
-c\int e^x q^2 t_n^2\,dx\le -c' n^{-4}
$$

for large $n$, by expanding the derivative and averaging $\cos^2(nx)$.
The conjugated difference has squared $H^{-1}_x L^2_y$ norm
$O(n^{-6})$, by moving the derivative to the test and the smooth
exponential weight on the compact support. The same holds with one
factor derivative. Thus even a fixed multiple of these lower-order
energies cannot restore the integrated sign on arbitrary such densities.
These tests share the required one-time marginals but are not claimed
to describe an evolving calibrated law.

## What remains possible

The calculation leaves open estimates using the actual reference law,
identities tying together different times, or a nonquadratic comparison.
Any attempted general proof via a single fixed quadratic pairing must
use additional restrictions on which sections can occur, beyond marginal
matching, bounded contrast without a smallness threshold, and the
first-order bounds illustrated here.
