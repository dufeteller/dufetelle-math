# A first absolute moment test on sparse variance bands

Retain the background assumptions of
[multiplier layer classification](MULTIPLIER_LAYER_CLASSIFICATION.md)
but delete its fourth moment condition. In particular these are still
joint point, bounded elliptic hypotheses with a smooth autonomous
positive bounded multiplier bounded away from zero, the reference
first moment spatial bound with exponent below one half, and the same
score, density, trace and strip inputs. Keep the full target (H).

Write $u=R[|V-n|]$, $v=R[(V-n)^2]$ and $l=|x-x_0|$.
For each fixed $a>0,M<\infty$ the following suffices for uniqueness
at every date and then on path space. There exist levels $r_j\downarrow0$
and widths $0<e_j<r_j$ such that
$$
 \liminf_{j\to\infty}\limsup_{s\downarrow0}
 \fint_s^{2s}\operatorname*{ess\,sup}_{
 a\le l\le t^{-M},\ |v-r_j|<e_j}
 \frac{v}{u}\,dt=0. \tag{1}
$$
Empty suprema are zero. The widths may be arbitrarily small. There
is no requirement on the intervening variance levels. In fact one
can replace the inner condition by distance to the level $r_j$
tending to zero in the following sense: take the infimum over
$0<e<r_j$ **after** the time limsup. Choosing widths within $1/j$
of that infimum recovers (1).

## Proof

In any good limiting profile of the linked classification let
$b=v_*(0)$ and $u_0$ be the limiting central absolute deviation.
The entire off-mean measure identity gives simultaneously
$$
 v_*(w)=b/Q(w),\qquad u_*(w)=u_0/Q(w).
$$
Indeed the absolute deviation is a bounded continuous test on the
compact multiplier interval after freezing the limiting mean.
If $b\ge d>0$, then at every finite position
$$
 v_*(w)/u_*(w)=b/u_0\ge\sqrt b\ge\sqrt d
$$
by Cauchy-Schwarz. A nonconstant $Q$ is continuous, nonincreasing
and diverges inward by log convexity. Hence every fixed level
$r\in(0,d)$ occurs at a finite inward position. This statement
does not require a bound on that position uniform in $r$.

Suppose a fixed scalar oscillation at bounded scaled displacements
on $v\ge d$ persists on a fraction at least $\beta>0$ along
shrinking slabs. Use (1) on the enlarged window with $a/2,M+1$.
Fix one $j$ with $r_j<d$ and inner time limsup below
$\beta\sqrt d/8$. By Markov, on a positive fraction of the
obstructed dates the band supremum is at most $\sqrt d/2$.
Select good dates there as in section 2 of the linked classification
and extract a profile centered at the obstruction. The scalar
oscillation makes $Q$ nonconstant. At the fixed inward position
realizing $r_j$ the approximating variances eventually lie strictly
inside the band and the ratios converge to at least $\sqrt d$.
The position stays inside the enlarged window. Section continuity
on positive strips makes this a contradiction even for essential
suprema. All levels and widths were fixed before profile extraction.

Thus scalar oscillations vanish in slab measure at high variance.
The same selection excludes variance oscillations of any fixed
size: if $b=0$ the variance profile is zero, otherwise a nonconstant
variance requires nonconstant $Q$ and one can select centers with
variance bounded below by shifting to the larger endpoint on a
slightly enlarged window. Section 3 of the linked classification
now applies unchanged, including its separate strip argument
to pass from one-time equality to equality of path laws.

## Strict moment comparison

Interpolation gives $v^3\le u^2 m_4$, where $m_4=R[(V-n)^4]$,
so $v/u\le\sqrt{m_4/v}$ on positive variance. Jensen in slab time
therefore gives (1) from the former fourth moment condition.

For strictness at the level of conditional distributions, take a
symmetric deviation from mean 2 with magnitudes $z$ and 1 of
probabilities $1-z^2$ and $z^2$ respectively, $0<z<1/2$.
Then $u\sim z$, $v\sim2z^2$, $m_4\sim z^2$. The new ratio tends
to zero uniformly as variance decreases, while $m_4/v\to1/2$.
The same limits hold after adding independent centered smooth
noise supported on $[-z^3,z^3]$. This is a distinction between
moment tests, not an example of a calibrated diffusion.

The new hypothesis is not a consequence of boundedness alone.
A mass $1-z$ at 2 with masses $z/2$ at 1 and 3 has $v/u=1$
at all positive levels $z<1$. Whether the dynamics under the
primitive hypotheses can sustain such profiles remains open.
This analytical argument has not been checked in Lean.

[Variance peak persistence](VARIANCE_PEAK_PERSISTENCE.md) removes the band hypothesis on a quantitative window.
