# A centered primitive for the real-factor comparison

## Theorem

Use the [real-factor slope theorem](LOG_SLOPE.md) with its price
atom, target (H), coefficient, coordinate and regularity hypotheses,
but remove the bound $L<\pi$. Write $P_i$ for the conditional
probabilities in the common coordinate $s\in(0,1)$ at a section
of positive price density. Define
$$
 H_i(s)=\frac{\int_{(0,s]}\sqrt v\,dP_i}{\int\sqrt v\,dP_i},
 \qquad
 d=\min_{0\le t\le1}\|t H_1+(1-t)H_2-\mathrm{id}\|_{L^2(0,1)} .
$$
Here $t$ is a mixing parameter. A sufficient condition for equality
of continuous path laws is
$$
 \operatorname{ess\,sup}_{\text{sections}}
 L_{\rm loc}\sqrt{\pi^{-2}+d^2}<2,\qquad
 L_{\rm loc}=\|\partial_s\log v\|_\infty
$$
with essential supremum for time times the common price law.
One can also take the better of this bound and $2L_{\rm loc}/\pi$
at each section before taking the essential supremum. Thus sections
with small slope require no distribution test. To infer uniqueness
of a class this must hold for every pair. No density of $P_i$ is
required.

At $d=0$ this permits $L_{\rm loc}<2\pi$ with a uniform gap.
For example $L_{\rm loc}\le5$ and $d\le1/5$ suffice since
$25(\pi^{-2}+1/25)<4$. A profile $v=e^{5s}$ combined with a
section of density proportional to $e^{-5s/2}$ gives $d=0$.
This illustrates the test only. It does not construct an LSV solution.

## Exact identity including atoms

Select the minimizing CDF $H$ by projection onto the segment as in
[the mixture argument](SEGMENT_COMPARISON.md), now with normalizers
$\int\sqrt v\,dP_i$. Thus $H$ is the CDF after square-root tilting
some measurable mixture $P=t_0 P_1+(1-t_0)P_2$.
Write $m_i=\int v\,dP_i$, $b=\int v\,dP$,
$m_*=m_1m_2/b$, and let $G$ be the CDF after **full** tilting of $P$
by $v$. The mixture flux identity gives, for the actual cumulative
difference $F$ per unit price, the variance flux $(a/m_*)J$, where
$$
 J=vF-\int_0^s v'F+G(s)A,\qquad A=\int_0^1 v'F .
$$
Freeze the section including $G$. For arbitrary $F\in L^2(0,1)$ set
$$
 f=\sqrt v F,\quad z=v^{-1/2}\left(\int_0^s v'F-G(s)A\right),
 \quad h=f-z/2,\quad \ell=v'/v .
$$
Both endpoint traces of $z$ vanish. The product rule in measures gives
$dz=\ell h\,ds-A v^{-1/2}dG$. Since $v^{-1/2}dG$ normalized to
mass one is precisely $dH$, integration yields
$$
 z(s)=\int_0^s \ell h-H(s)\int_0^1\ell h,\qquad
 \int FJ=\|h\|^2-\|z\|^2/4 .
$$
Conversely for any $h$ the displayed $z$ and $F=(h+z/2)/\sqrt v$
recover this flux by differentiating $\sqrt v z$ and integrating
between the endpoints. In particular the norm of the displayed
operator $h\mapsto z$ below two with uniform gap is itself a
sufficient test.

## Orthogonal splitting of the input

Write $u=\ell h$, $m=\int_0^1 u$, $u_0=u-m$. Then
$$
 z=\int_0^s u_0+(s-H(s))m,\qquad
 \|u\|^2=\|u_0\|^2+m^2 .
$$
The primitive of $u_0$ has zero trace at both ends. Dirichlet
Poincaré and two-dimensional Cauchy-Schwarz give
$$
 \|z\|\le\pi^{-1}\|u_0\|+d|m|
 \le\sqrt{\pi^{-2}+d^2}\,\|u\| .
$$
Independently, averaging the two endpoint primitives cut according
to $H$ gives $\|z\|\le 2\|u\|/\pi$ by the reflected inequality
of the slope proof. Equivalently, for a deterministic cut use the
left primitive before the cut and minus the right tail afterwards.
These estimates apply to the same $H$. Thus if the better coefficient
times $L_{\rm loc}$ is bounded by $2\theta<2$, the price pairing
dominates $(1-\theta)\|f\|^2/(1+\theta)$.
For $H(s)=s$, $\ell=2\pi$, $h=\cos(\pi s)$ one obtains
$z=2\sin(\pi s)$ and equality at zero pairing. This is sharp for
this metric on arbitrary inputs at that section, not a counterexample
to uniqueness.

The distance loss can also be attained for $0\le d\le1/(\pi\sqrt2)$.
Take $H(s)=s-d\sqrt2\sin(\pi s)$, a nondecreasing CDF, and
$u(s)=\pi^{-1}\sqrt2\cos(\pi s)+d$. Both inequalities in the
orthogonal splitting are equalities. A constant positive log slope
realizes $h=u/\ell$ and a probability proportional to
$v^{-1/2}dH$ realizes the prescribed CDF.

## Mixed flux and restarts

The projection split of the direct proof now uses multiplication by
$a v/m_*$. It is important to change the mixed part as well.
After factoring out $\rho\sqrt{da v}$, where here $d$ inside the
square root denotes factor variance, the mixed measure per price
is a combination of the signed difference with coefficient
$(1-t_0)/\sqrt{m_1}+t_0/\sqrt{m_2}$ and the mixture with coefficient
$q(1/\sqrt{m_1}-1/\sqrt{m_2})$. The square of the first coefficient
is at most $1/m_*$ by convexity. The absolute second coefficient is
at most $C\|F\|$ since $q|m_1-m_2|=|A|$. The bounded variation
estimate, principal correlation gap and precompactness of the
integral remainder therefore hold exactly as required in the
[direct proof](POINT_CUMULATIVE.md). No derivative of the selector
is taken. Its energy inequality and common trace identify all dates.

At fixed-denominator restarts the centering term is absent and the
new slope bound alone would not justify the original unweighted
estimate. Instead use the equivalent factor weight $e^{-Ks}ds$.
Under conjugation by $e^{-Ks/2}$ the lower integral operator
$F\mapsto\int_0^s v'F$ has norm at most $2\|v'\|_\infty/K$
by Young. Choose $K$ so this costs less than half the ellipticity
margin left by the correlation gap. The weight pulled back to the
factor has bounded log derivative and is comparable to the old one.
The fixed-denominator argument of the direct proof now applies to
every cylinder-weighted restart and identifies the path law.

This analytical criterion still assumes bounded multipliers, the
real-factor coefficient conditions and a common coordinate. The
Lean module contains the scalar and norm estimates only.
