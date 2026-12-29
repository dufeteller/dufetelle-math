# Classification of the remaining multiplier profiles

## Conditional theorem

Use the hypotheses of [first moment time rigidity](FIRST_MOMENT_TIME_RIGIDITY.md)
for its first conclusion only. In particular retain the joint point
start, full (H), bounded uniform ellipticity, bounded drift, spatial
regularity of the primitives, smooth autonomous bounded positive
multiplier separated from zero, the reference first moment bound
$\operatorname{Lip}_x n\le Ct^{-\kappa}$ with $\kappa<1/2$,
and the global score, trace and strip inputs. Delete the strengthened
scalar tail bound. There is no conditional transport or second
moment derivative assumption.

Write $v=R[(V-n)^2]$ and $m_4=R[(V-n)^4]$. The following
additional test suffices for equality at every date and on path
space. For each fixed $a>0,M<\infty$ require that
$$
 \lim_{\delta\downarrow0}\limsup_{s\downarrow0}
 \fint_s^{2s}
 \operatorname*{ess\,sup}_{a\le |x-x_0|\le t^{-M},\ 0<v\le\delta}
 \frac{m_4}{v}\,dt=0. \tag{1}
$$
An empty supremum means zero. Uniformly bounded conditional kurtosis
$m_4\le C v^2$ suffices, but no particular rate in (1) is required.
The test only concerns sections with small positive variance.
It is not automatic for a bounded multiplier: a Bernoulli mixture
of two distinct fixed positive levels with one weight tending to
zero has $m_4/v$ tending to their squared separation.

## 1. The entire off-mean measure is stationary in the profile

Take the good sequences of dates and outward centers used in
section 3 of first moment time rigidity, in any fixed polynomial
window away from the initial price. Write $w$ for outward displacement
in units $h=t/(1+|x-x_0|)$ and $Q(w)$ for the limiting normalized
price density, $Q(0)=1$. By [variance layers](VARIANCE_LAYER_DIRECTION.md)
and first moment time rigidity, $Q$ is positive, log convex and
nonincreasing, and
$$
 Q(w)v_*(w)=b
$$
for a constant $b\ge0$. The first moment limit $n_*$ is independent
of $w$. The scaled conditional multiplier laws converge on a further
subsequence to probabilities $\mu_w$ on the fixed compact multiplier
interval, locally uniformly in $w$ in the weak topology. Indeed the
factor section compactness estimate there gives equicontinuity up
to a vanishing error for each bounded Lipschitz multiplier test.
Use a countable dense family and compactness of the interval.

For any continuous nonnegative function $f$ on that interval,
$$
 B_f(w)=Q(w)\int (z-n_*)^2 f(z)\,d\mu_w(z)
$$
is convex. To see this freeze the multiplier test in price at
the center, keeping the factor variable free. The error on scaled
compacts tends to zero by uniform spatial Lipschitz continuity and
uniform continuity of $f$. Use the joint Gaussian mixture over the
last $A h^2$ at the same starting date for all scaled prices,
as in [midpoint affinity](SCALAR_MIDPOINT_AFFINITY.md).
Its integrated error divided by the central price density tends
to zero for fixed $A$, since $t^{-\kappa}\sqrt A h\to0$.
Multiply the Gaussian midpoint inequality by the same nonnegative
factor test at all three prices, and integrate in the factor and
the starting mixing law. Cauchy-Schwarz gives
$$
 B_f(w)\le e^{C u^2/A}\sqrt{B_f(w-u)B_f(w+u)}
$$
after passage to the sequence limit for fixed $w,u,A$.
Let $A$ tend to infinity and use the arithmetic mean inequality.
Continuity gives convexity, including at zeros.

Since $0\le B_f\le b\|f\|_\infty$ on the entire real line,
$B_f$ is constant. By uniqueness of finite measures and division
away from $n_*$ this proves
$$
 Q(w)\mu_w|_{\{z\ne n_*\}}=\mu_0|_{\{z\ne n_*\}}.
$$
Equivalently, as an identity of measures,
$$
 \mu_w=Q(w)^{-1}\mu_0+(1-Q(w)^{-1})\delta_{n_*}.
 \tag{2}
$$
For $Q(w)<1$ this formula is interpreted algebraically. Positivity
requires $Q(w)\ge\mu_0(\{z\ne n_*\})$. The center mass at its mean is at least $1-\inf Q$.
At every inward point with $Q(w)>1$, formula (2) forces a
positive atom at the mean.

## 2. A small-variance test rules out a nonconstant price profile

If $Q$ is nonconstant, monotonicity and convexity of $\log Q$
force $Q(w)\to\infty$ as $w\to-\infty$ by a secant bound.
If also $b>0$, then (2) gives
$$
 v_*(w)=b/Q(w)\to0,\qquad
 \frac{\int (z-n_*)^4\,d\mu_w}{v_*(w)}
 =\frac{\int(z-n_*)^4\,d\mu_0}{b}\ge b .
$$
Thus the variance tends to zero inwards entirely by losing the
mass away from its mean. No tail estimate for the scalar price
was used.

To check the time quantifiers, suppose a fixed positive midpoint
defect at bounded scaled displacement on $v\ge d>0$ persisted
on a positive fraction of dates along shrinking slabs. Choose
$\delta>0$ by (1) so the dates where the supremum there exceeds
$d/2$ occupy less than half that fraction by Markov's inequality.
Use a slightly enlarged window, say $a/2$ and exponent $M+1$.
Select remaining dates and centers with the defect, scalar
good-date bound and vanishing time errors of first moment rigidity.
The resulting profile has $b\ge d$ and nonconstant $Q$.
At a fixed sufficiently negative $w$ its variance lies strictly
between zero and $\delta$, and its fourth-to-second ratio is at
least $d$. Local convergence of the moments contradicts the choice
of dates. Essential suprema suffice by continuity of the sections
on positive strips. The same proof excludes a fixed oscillation
of $v$ within a bounded multiple of $h$: when $b=0$ the profile
variance is identically zero, and when $b>0$ it is constant.
Hence on each such window both the high-variance midpoint test
and vanishing local variance oscillation hold in slab measure.

## 3. Entropy localization

Use [two-moment localization](TWO_MOMENT_LOCALIZATION.md) with the
smoothed variance cutoff of variance layers. Only a fixed polynomial
window is needed. Indeed under the contradiction hypothesis
$c/t\le Y=1+\log(1/E)\le C t^{-P}$ by two growth estimates.
Choose $2M+1>P$. On $l>t^{-M}$ use unrestricted signed production
as in [polynomial windows](POLYNOMIAL_PRICE_WINDOWS.md), at cost
$CE(1+L)$ in $tE'$ by the Gaussian price tail and the global
score moment. Here $L$ has bounded dyadic first averages.

Near zero one can avoid any uniform central variance estimate.
For each fixed small $a>0$, on $l<2a$ the central conditional
tail estimate in [averaged variance](AVERAGED_VARIANCE.md) gives
$v\le C(t(1+H_0(t))+a^2)$ with $H_0$ of bounded dyadic second
averages. Thus for any fixed variance cutoff $d$ choose $a$ small
enough that this region has $v<d/2$ except on a vanishing fraction
of dates. Use only the low-variance estimate there.

For explicit cutoffs, multiply the smoothed high-variance cutoff
by a smooth price cutoff equal to one on $[2a,t^{-M}]$ on each
ray and supported in $[a,2t^{-M}]$. Its extra spatial derivative
is $O(1/a)$, costing $O_a(t E)$ in $tE'$. The cutoff is applied
after the global entropy identity, so no time derivative enters.
Use the profile conclusions on the enlarged window. The
variance smoothing derivative costs $o_d(1)EY$ as in variance
layers. All cells of the averaged-gradient argument intersecting
the high region inside $l\le C\sqrt{tY}$ lie inside the enlarged
window or the already excluded central low-variance region.
On discarded dates use the unrestricted signed bound. The same
backward integration as in two-moment localization contradicts
$Y\ge c/t$. The retained positive-strip uniqueness and continuity
then identify trajectory laws after equality at each date.

The test (1) and the other analytic inputs remain additional.
This classification does not exclude the off-mean mixture under
(H), (L), (C) alone and has not been verified in Lean.

[Weighted joint flatness](WEIGHTED_JOINT_FLATNESS.md) controls the same-draw score cost without the fourth moment test.
