# An initial concentration obstruction to conditional mixture tests

## Result

The [segment criterion](SEGMENT_COMPARISON.md) is not implied by
(H), (L), (C), even for a smooth positive-factor model with independent
noises. The obstruction holds for **every** pair of continuous
solutions with the specified initial law, including a solution paired
with itself. It is not a counterexample to uniqueness. It rules out
one proposed route to a general proof.

Use physical multiplier $Y$ and any finite positive scale $B(t,x)$
continuous at $(0,x_0)$. Write $b=\log B(0,x_0)$ and $K=16384$.
If the segment test holds a.e. on any initial time interval, then
the common initial factor law must satisfy
$$
 \Pr(|\log Y_0-b|\le K)\ \ge\ 11/32 .
$$
No regularity of transition densities, lower bounds on price
probabilities or limiting conditional distributions are used.

## Section estimate

For a probability $P$ of $v=Y/B$, let $Z=E_P\max(1,v)<\infty$ and
$C$ be its CDF after weighting by $\max(1,v)$ and normalizing.
Suppose
$$
 \int_0^1 C^2\,dv/v+\int_1^\infty(1-C)^2\,dv/v\le1.
$$
Since $C(e^2)\le e^2/Z$, integrating the upper term on $[1,e^2]$
gives $2(1-C(e^2))^2\le1$. In particular $C(e^2)>1/4$ and
$Z<4e^2<36$. Below one, $K C(e^{-K})^2\le1$, so
$$
 P(v\le e^{-K})=Z C(e^{-K})\le36/128 .
$$
Above one, $P(v\ge e^K)\le36e^{-K}\le36/K$. Consequently
$P(|\log v|\le K)\ge 11/16$, since
$36/128+36/16384<5/16$.

A convex mixture of the two weighted CDFs is the weighted CDF of
a convex mixture of the original probabilities, by rescaling the
mixing coefficients inversely to their normalizers. Thus at every
good section, the sum of the **original** conditional probabilities
of this window is at least $11/16$. This implication is pointwise
and requires no measurable selection. It also works for an infimum
at most one by compactness of the mixing segment and Fatou.

## Return to the price atom

Define $A_i(t)=\{|\log Y_t^i-\log B(t,X_t^i)|\le K\}$.
For a.e. time, if the good sections have common price mass $p(t)$,
integration gives
$$
 (11/16)p(t)\le\Pr_1(A_1(t))+\Pr_2(A_2(t)).
$$
The good set is measurable, for instance by the distance to the
CDF segment using rational mixture weights when the section norms
are finite, as they are here by the moment bounds. Along every
sequence tending to zero, continuity of paths and of the scale at
the price atom gives
$$
 \limsup_{t\downarrow0}\Pr_i(A_i(t))
 \le\Pr(|\log Y_0-b|\le K)
$$
by the closed-window inequality and reverse Fatou. This proves
the necessary condition if $p(t)=1$ a.e. In particular for an initial
law with at most $1/3$ in any such window,
$\operatorname{ess\,limsup}_{t\downarrow0}p(t)\le32/33$.
The test fails on positive price mass, not just at the initial date.

## Explicit data in the V5 formulation

Use [the hypotheses file](../LSV/Calibration/V5/Hypotheses.lean)
on $I=(0,\infty)$, segment $[1,2]$, any finite horizon, and
$$
 a=1,\quad b_{\rm drift}=3-y,\quad \eta=\sqrt y,\quad
 \rho=0,\quad V=y,\qquad X_0=x_0 .
$$
Let $\log Y_0$ have equal masses at $-40000,0,40000$.
Every closed interval of radius $K$ contains at most one atom.
All moments of either sign at time zero are finite. The same
obstruction works with smooth compactly supported bumps of mass
$1/3$ within distance one of those three log levels.

* (H) holds with constant bounds one. The normalization scale from
  the article is constant, distinct from the comparison scale $B$,
  so its scalar integrability is automatic.
* For (L) take $U=1+y^4+y^{-2}$ and $R=U+y^{-3}$. The factor
  generator gives
  $$
    \mathcal L U=18y^3-4y^4-3y^{-3}+2y^{-2}.
  $$
  Hence $\mathcal L U+R\le21U$ by $y^3\le1+y^4$.
  Sublevels are compact inside the interval. Use rate one and
  majorant $e^{-U}$, integrable by the quartic tail. The derivative
  envelope follows since $R,U,|U_y|,|U_{yy}|$ are bounded by a
  constant times $U^2$, hence by a constant times $e^U$.
  The initial price exponential and initial potential are integrable.
* For (C) the directions are $\ell=0$, $a_Y=1$, $k_Y=0$.
  The correlation gap is one and the only entropy square is
  $(5/2-y)^2/y$. This and $(|3-y|+y)^{5/4}$ are bounded by $C R(y)$.
  Choose $h=5/4$, $\beta_{\max}=3/2$. For $1<\beta<3/2$,
  $$
   y^{-\beta}+(y/z)^\beta
   \le 1+y^{-3}+(y^{2\beta}+z^{-2\beta})/2
   \le C(R(y)+R(z)).
  $$
  The directional derivatives are classical on the open interval.

The factor has inward ratio six. Localization of Itô's formula
with the displayed potential and Gronwall gives uniform unconditional
second and inverse second moments by Fatou. Thus the failure persists
with the extra unconditional moments of the cutoff comparison.
For these data a proof under HLC cannot require the signed segment
test at a scale continuous and positive at the initial price.
Other metrics, a singular scale or a different comparison argument
are not excluded. The Lean checks accompanying this note cover the
scalar bounds, not stochastic existence or a nonuniqueness claim.
