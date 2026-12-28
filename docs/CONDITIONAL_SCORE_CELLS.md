# Conditional score averages on factor intervals

Keep the bounded elliptic joint setting, (H), matched initial levels,
mixed trace, scaled density power and strip assumptions of
[scalar upper hazard](SCALAR_UPPER_HAZARD.md). Delete the transformed
supporting inequality. The following test uses original coordinates
only and permits scores without any positive exponential square moment.

At fixed $(t,x)$ put $w=y/\sqrt t$, write $R(dw)=r(w)dw$ for the
reference conditional law in that coordinate, and transport the
function
$$
 S=t|\nabla_{x,y}\log R_{\rm original}(t,x,y)|^2
$$
to the same coordinate. Let $A=1+|x-x_0|^2$. Take a countable
partition into intervals $I$ of positive mass $p_I=R(I)$,
allowed to depend on the section. Define
$$
 m_I=p_I^{-1}\int_I S\,dR,\quad
 d(v,w)=\left|\int_v^w r(s)^{-1}ds\right|,\qquad
 L_I=\int_I S(w)\left(\frac1{p_I}\int_I d(v,w)\,dR(v)\right)dR(w).
$$
For almost every small-time section suppose a partition exists with
$$
 \sup_I L_I\le \ell,\qquad
 \sum_I p_I\exp(\eta m_I/A)\le M . \tag{1}
$$
Here $\eta>0,M<\infty$ are fixed and $\ell$ is sufficiently small
depending only on the comparison constants. Then the original
one-time laws and the trajectory laws agree. We use only the
consequences uniform in the partition, so no measurable selection
of endpoints is required.

## Why averaging works

Take a competing section $P$ of finite relative entropy $F$ and
finite scaled relative factor Fisher integral $I_P$. With
$f=\sqrt{dP/dR}$ we have $4\int |f'|^2dR=I_P$. Weighted
Cauchy-Schwarz on the interval between $w$ and $v$ gives
$$
 f(w)^2\le2 f(v)^2+2 d(v,w)\int_I |f'|^2dR.
$$
Average in $v$ under $R$ conditioned on $I$, then integrate in
$w$ against $S\,dR$ on $I$ and sum. This yields
$$
 P(S)\le2\sum_I P(I)m_I+\tfrac{\ell}{2}I_P
 \le (2A/\eta)(F+\log M)+\tfrac{\ell}{2}I_P .
$$
The second step is the discrete entropy inequality and the
log-sum inequality. It holds for countably many cells by
truncating the nonnegative observable. Also $R(S)\le A\log M/\eta$
directly by Jensen. These arguments apply first on sections with
positive regular densities as in the retained strip hypotheses.

Consequently $\sqrt t|n_x|\le C(1+|x-x_0|)$ for the reference
mean by differentiation, as needed for the forward estimate of
scalar upper hazard. In the notation of
[reference comparison](REFERENCE_SCORE_FORM.md),
$I_P=tP(Y^2)\le t\mathcal D^2/c_1$. Since
$H^2\le\min(F,2)$, one obtains
$$
 H^2 K^2\le C A F/t+(\ell/c_1)\mathcal D^2 .
$$
Choose $\ell<c_0c_1/(2C_0)$ in the production inequality of that
note. After absorption the score contribution is bounded by
$C E/t+C\int q F u^2$ with $u=|x-x_0|/\sqrt t$.
Section 3 of scalar upper hazard applies verbatim. It gives the
backward logarithmic bound contradicting the forward estimate
if entropy is ever positive, then fixed-coefficient identification
on positive strips and continuity give path uniqueness in law.

## Checking the test without the double integral

For a bounded interval with density ratio
$\sup_I r/\inf_I r\le D$ we have $L_I\le D |I|^2m_I$.
Indeed $d(v,w)\le |I|/\inf_I r$ and $p_I\le |I|\sup_I r$.
The test therefore tolerates large local averages on sufficiently
short intervals, charging them under their actual probabilities.

For a section-level illustration take an $x$-independent scaled
density proportional to
$$
 \exp\left(-w^2/2+\sum_{j\ge2}j^{-2}\psi(j^4(w-j))\right),
$$
where $\psi$ is smooth, supported inside $(0,1)$, with derivative
bounded away from zero on some subinterval. Here $S$ is the
square of the log derivative in $w$. No positive exponential
moment of $S$ exists. On a subinterval of length comparable to
$j^{-4}$ it is at least $c j^4$ and the density is comparable
to $\exp(-j^2/2)$.

Divide each unit interval $[k,k+1)$ into
$\lceil(1+|k|)/a\rceil$ equal cells for fixed small $0<a<1$.
Density ratios are uniformly bounded there. The integral of the
squared bump derivative on a whole unit interval is bounded
independently of $k$ by scaling. Thus on each cell
$m_I\le C((1+|k|)^2+|I|^{-1})$ and $L_I\le C(a^2+a)$.
Choose $a$ small first and then $\eta$ small. The Gaussian tail
gives (1) uniformly for $A\ge1$. This illustrates the difference
between exponential moments of cell averages and of the pointwise
score. It is not a construction of a calibrated solution.

The interval estimates are additional assumptions. They have not
been derived under (H), (L), (C), and the proof is analytical,
without Lean verification.

[Local dissipation on dyadic grids](LOCAL_DISSIPATION_GRID.md) gives a stopping test and shows why global polynomial score moments alone cannot imply the transfer.
