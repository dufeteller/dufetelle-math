# Nonmonotone multipliers with a time-independent ordering

## Result

In [averaged factor comparison](AVERAGED_FACTOR_COMPARISON.md)
delete uniform strict monotonicity. Retain the local chart and
mean hypotheses, full (H), joint point start, spatial regularity,
bounded factor volatility and at most linear drift growth there.
Assume the same local-in-price upper growth
$V(t,x,y)\le C_J\exp(C_J y^2)$. Replace monotonicity by the
following requirement at almost every fixed price $x$:

For every pair $y,y'$ the sign of
$V(t,x,y)-V(t,x,y')$ does not reverse for almost all sufficiently
small dates, with the time interval common to the pairs on a
given compact box. Ties are allowed. More precisely, for each
pair either the difference is nonnegative a.e. on that interval
or it is nonpositive a.e. there.

This permits $V(t,x,y)=\Phi(t,x,F(x,y))$ with $\Phi$ nondecreasing
in its last argument and $F$ arbitrary subject to the other
regularity conditions. In particular $F$ may have multiple peaks
and flat regions. No slow time variation is required.

For every compact price interval $J$, $0<\delta<1$ and finite
$p\ge1$ we have
$$
 \int_\delta^1\int_J \int\!\!\int
 |V(Ts,x,y)-V(Ts,x,y')|^p
 P_1(Ts,x,dy)P_2(Ts,x,dy')\,dx\,ds\longrightarrow0 . \tag{1}
$$
This includes the case of two draws from the same section.
Consequently the competing means converge to one another in this
averaged $L^p$ sense. The assertion concerns the values of the
multiplier. It does not identify which branch of a noninjective
profile the factor occupies.

## 1. The effective coefficient has vanishing conditional dispersion

Make a common extraction as in the linked proof. Write
$A(s,x,y)=\bar C_{11}(s,x,y)$ and
$D(s,x)=\bar a(s,x)Z'(x)^2$. Choose measurable versions, with
$A$ continuous in the spatial variables for almost every $s$.
Equation (3) there, which precedes any use of monotonicity, says
that every optimal factor endpoint satisfies $A(s,x,y)=D(s,x)$
at almost every $(s,x)$.

Fix a bounded factor interval $K$ and a regular horizon $s$.
Then for each law
$$
 \int_J P_i(Ts,x)[1_K|A(s,x,\cdot)-D(s,x)|]\,dx\to0 .
 \tag{2}
$$
Indeed at a regular price $x$ any closed subset of $K$ separated
in $A(s,x,\cdot)$ from $D(s,x)$ excludes all optimal endpoints.
Compactness gives a strict cost gap on a small price neighborhood,
using half the separation for the limiting closed event.
The terminal upper bound and scalar density lower bound in
averaged factor comparison give an exponentially small integrated
conditional probability of that event. To replace the base price
by the integration variable use spatial continuity of $A$ uniformly
on $K$ and choose Lebesgue points of $D(s,\cdot)$. On arbitrarily
small such intervals the average oscillation from the base value
is arbitrarily small. Finite disjoint Vitali selection and local
boundedness give (2). Integrate in $s$ by domination. This step
does not select a measurable optimizer.

## 2. Transfer from the effective coefficient to the actual multiplier

The sections depend on $T$, so direct weak-star passage against
their product would be invalid. Instead partition $K$ into finitely
many cells of diameter at most $h$ with representatives $y_j$.
For fixed $x,j,k$, the ordering gives
$$
 a(Ts,x)|V(Ts,x,y_j)-V(Ts,x,y_k)|
 \ \overset{*}{\rightharpoonup}\
 |A(s,x,y_j)-A(s,x,y_k)|
$$
in time, because one fixed sign works for the difference and its
limit. Refine the cell quantization along a countable sequence
of meshes. The statement holds at the necessary representatives
by the spatial Lipschitz bounds of the common extraction.

Let $E_{jk}$ be the fixed set of $(s,x)$ where
$|A(s,x,y_j)-D(s,x)|\le C h$ and
$|A(s,x,y_k)-D(s,x)|\le C h$, with $C$ larger than twice the
spatial Lipschitz constant of $A$ on the box plus two.
By (2) the integrated product probability of draws in $K$
whose cell pair fails this test tends to zero for fixed $h$.
For the remaining pairs, bound the integrated absolute multiplier
difference by
$$
 C'h |J|+
 \int_\delta^1\!\!\int_J
 \max_{j,k}1_{E_{jk}}
 |V(Ts,x,y_j)-V(Ts,x,y_k)|\,dx\,ds .
$$
A sum over all pairs would give a mesh-dependent loss. Instead
observe that the eligible indices form a single set at each
$(s,x)$. Its largest and smallest multiplier values can be
chosen by an ordering **independent of $T$**. For precision,
rank the finite representatives at each price by their integrals
over the common small-time interval of the ordering assumption,
breaking ties by index. The integrals are measurable in price
and a tie implies equality a.e. in time. Hence the extreme
eligible pair is a measurable function of $(s,x)$ independent
of $T$, up to null sets. An empty set contributes zero.

Use $a\ge a_{\min}$ to insert $a(Ts,x)/a_{\min}$ in the last
bound. Split according to the finitely many selected pairs,
use the weak-star limits against the **fixed selection sets**
at each price, and then integrate by dominated convergence.
The limiting contribution is at most $2Ch |J|/a_{\min}$ since
both selected effective values are within $Ch$ of $D$.
Let $h$ tend to zero. This proves the assertion for absolute
differences with both factors in $K$. Local boundedness gives
the same for every finite power there.

## 3. Tails and interpretation

The integrated conditional Gaussian tail estimate in averaged
factor comparison bounds moments of every fixed exponential
square weight on $J$ at sufficiently small times. To remove the
restriction to $K=[-M,M]$, use Cauchy-Schwarz under the joint
measure $ds\,dx\,P_1P_2$, the uniform $2p$ moment of the
multiplier and the vanishing probability of either draw outside
$K$ as $M$ tends to infinity. This also handles terms in which
the large multiplier and the outlying factor come from different
draws. This proves (1) on the extraction, hence on the full
sequence by contradiction. Conditional Jensen gives the mean
comparison.

The theorem above uses
only the stated ordering. It neither implies positive-time
uniqueness nor derives the chart condition from (H), (L), (C).
This proof is analytical without Lean verification.

[Strong tangent profiles](STRONG_PHASE_TRACE.md) gives individual convergence and a criterion for crossing levels.
