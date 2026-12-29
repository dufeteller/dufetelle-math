# A three-level obstruction to a universal quadratic flux metric

The [rank-one improvement](RANK_ONE_DOUBLE_TAIL.md) cannot be
iterated to arbitrary contrast using a single law-independent quadratic
metric required to work pointwise for all conditional laws. This is
an obstruction to that proof strategy, not a pair of LSV solutions.

## 1. A necessary test with genuine probabilities

Write $\Phi(p)=Vp/p(V)$ for the normalized flux of a probability.
At a positive probability on three levels its derivative on zero-mass
directions is
$$
 D\Phi(p)d=(Vd-\Phi(p)d(V))/p(V).
$$
If a fixed positive definite inner product makes
$\langle p-q,\Phi(p)-\Phi(q)\rangle\ge0$ for all probability pairs,
test with $q=p+\epsilon d$ at an interior point. Every direction
is admissible for sufficiently small $\epsilon$. Divide by
$\epsilon^2$ and pass to the limit, then let $p$ approach each
vertex. The necessary conditions are accretivity in the same metric
of all three maps $Vd-e_jd(V)$. This argument also applies to
a metric on cumulative differences by pulling it back to the
two-dimensional subspace of cumulative signed measures.

## 2. Explicit incompatibility

Rescale levels to $(1,N,N^2)$ with $N>1$. In coordinates
$d=(x,-x-y,y)$ the maps in order are
$$
 A_1=\begin{pmatrix}N&N-N^2\\0&N^2\end{pmatrix},\quad
 A_2=\begin{pmatrix}1&0\\0&N^2\end{pmatrix},\quad
 A_3=\begin{pmatrix}1&0\\N-1&N\end{pmatrix}.
$$
Let the metric matrix have entries $P_{11}=a,P_{12}=P_{21}=b,P_{22}=c$
and $\Delta=ac-b^2>0$. For any real two-by-two matrix $M$,
$\det(\operatorname{sym}M)=\det M-(M_{12}-M_{21})^2/4$.
Apply this to $M=PA_j$. Nonnegative determinants require
$$
 |a-b|,\ |c-b|\le\frac{2\sqrt N}{N-1}\sqrt\Delta,\qquad
 |b|(N^2-1)\le2N\sqrt\Delta .
$$
The middle-level constraint implies $|t|\le2N/(N^2+1)$ for
$t=b/\sqrt{ac}$. Adding the two outer constraints and using
$a+c\ge2\sqrt{ac}$ yields
$$
 \frac{N-1}{N+1}\le\sqrt{\frac{1-t}{1+t}}
 \le \frac{2\sqrt N}{N-1}.
$$
At $N=9$ the left endpoint is $4/5$ and the right is $3/4$.
More generally incompatibility holds whenever
$(N-1)^2>2\sqrt N(N+1)$.

This finite-dimensional test is exact for the three vertex matrices.
When the last inequality is reversed weakly, choose $a=c=1$ and
$b=2N/(N^2+1)$. The determinant tests hold, and each symmetric part
has a strictly positive diagonal entry by the triangular formulas.
Thus they are positive semidefinite, as are convex combinations.
This sufficiency concerns only the three-level flux.

## 3. Continuous profiles and scope

A continuous strictly increasing profile with supremum/infimum
ratio greater than 81 contains an interior geometric triple of
ratio 9 between adjacent levels. Even at ratio 81 one can use
$N<9$ sufficiently close to 9 by strictness. For the weighted
cumulative space of the double-tail proof the two cumulative basis
functions are signed indicators of disjoint intervals of positive
length. They are linearly independent. Thus any bounded coercive
quadratic form, including arbitrary bounded nonlocal corrections,
restricts to a positive definite matrix as above.

If the proposed pointwise inequality only covers smooth positive
densities, approximate each atom by smooth narrow probability bumps
with a vanishing common strictly positive smooth background.
The cumulative functions and those of the normalized flux converge
almost everywhere away from the three levels by continuity and
boundedness of the multiplier. They are bounded by one, so convergence
holds in the cumulative space with integrable weight. Boundedness of
the metric passes the inequality to the limit.

The obstruction already applies at zero correlation. It does not test
law-dependent metrics, estimates using space-time cancellation, or
constraints on conditional laws from the actual evolution. Nor does
it imply failure of nonlinear uniqueness. This is an analytical note.
