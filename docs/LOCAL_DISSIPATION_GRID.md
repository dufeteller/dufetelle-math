# Local dissipation, a stopping test and a limitation of global moments

Keep the notation and hypotheses of
[conditional score averages](CONDITIONAL_SCORE_CELLS.md) except for
its partition test. In particular $w=y/\sqrt t$, $R(dw)=r(w)dw$,
$S$ is the squared scaled conditional score and $A=1+|x-x_0|^2$.
The dissipation used below is the conditional integral of $S$,
including its price component. No implication from the article's
global energy bounds is assumed.

## A sufficient mass estimate at fixed resolutions

For each integer $k\ge0$ use the grid of half-open intervals
of length $h_k=2^{-k}/\sqrt A$ with origin zero. Let $U_k$ be
the union of those cells $I$ for which
$$
 h_k^2\int_I S\,dR>\delta R(I).
$$
For one sufficiently small structural $\delta>0$ assume uniformly
over almost all small-time sections that
$$
 R(U_k)\le C\exp(-c4^k),\qquad k\ge0. \tag{1}
$$
Then the one-time and trajectory laws agree under the retained
comparison hypotheses. There is no inverse-density integral to check.

Indeed stop each branch at the first cell outside $U_k$. For a
stopped cell of length $h$ and mass $p$, the scaled factor component
of $S$ is $|(\log r)'|^2$. Therefore
$$
 \operatorname{osc}_I\sqrt r
 \le \sqrt{h\int_I |(\sqrt r)'|^2}
 \le \tfrac12\sqrt{\delta p/h}.
$$
Since $\sqrt{p/h}$ lies between the extreme values, for
$\delta\le1$ the density ratio is at most nine. It follows that
$L_I\le9 h^2 m_I\le9\delta$ in the notation of the cited note.
Choose $9\delta$ below its absorption threshold. The set never
stopped has zero $R$ mass by (1), and the total mass stopped at
level $k\ge1$ is at most $C\exp(-c4^{k-1})$. On that level
$m_I/A\le\delta4^k$. Summing gives the required exponential
average for $0<\eta<c/(4\delta)$, including the bounded level
zero term. Null residual sets can be ignored in every integral
since the competing section is absolutely continuous relative to
the positive reference.

The exponent in (1) can equivalently be obtained by bounding
$\int_{U_k} S\,dR\le C A\exp(-c4^k)$, up to changing constants.
One direction follows from the definition of $U_k$. For the other,
apply the stopping argument starting at level $k+1$ inside the
bad cells of level $k$. The mass stopped at level $j>k$ is at most
$C\exp(-c4^{j-1})$ and its integrated score costs at most
$\delta A4^j$ times that mass. Summing proves the claim with a
smaller exponent.

## Why total Fisher control does not suffice for this transfer

Here is a single smooth positive section, independent of price,
comparable above and below to a standard Gaussian. It has finite
moments of $S$ of every polynomial order, yet fails even
$$
 P(S)\le C(1+\mathrm{KL}(P\Vert R))+\epsilon I_P \tag{2}
$$
for every fixed finite $C,\epsilon\ge0$, with
$I_P=\int |(\log(dP/dR))'|^2\,dP$.
It follows in particular that the interval criterion and (1)
cannot hold for this section with $A=1$.

Choose a smooth cutoff $\chi$ supported in $(0,1)$, equal to one
on $[1/4,3/4]$, and put
$$
 r(w)=Z^{-1}\exp\left(-w^2/2+
 \sum_{j\ge2}\chi(j(w-j))\sin(j^2(w-j))\right).
$$
The supports are disjoint and locally finite. The log derivative
is bounded by $C(1+w^2)$, proving the moment assertion. Take a
smooth $0\le f\le1$ supported in $(1/4,3/4)$ and equal to one
on $[1/3,2/3]$. Put $f_j(w)=f(j(w-j))$,
$b_j=R(f_j^2)\asymp e^{-j^2/2}/j$ and
$$
 dP_j/dR=\tfrac12+\tfrac{f_j^2}{2b_j}.
$$
These are positive smooth likelihoods. Since their supremum is at
most $1/b_j$, their entropies are $O(j^2)$. Direct differentiation
gives $I_{P_j}\le 2R(|f_j'|^2)/b_j=O(j^2)$.
On the plateau, with $s=j(w-j)$, the score is
$-w+j^2\cos(js)$. Its square is at least
$j^4\cos^2(js)/2-w^2$. The integral of $\cos^2(js)$ on
$[1/3,2/3]$ tends to $1/6$, and the density there is uniformly
comparable to $e^{-j^2/2}$. Consequently $P_j(S)\ge c j^4$
for all large $j$, contradicting (2).

The sum defining $r$ may start at any large index. For every fixed
finite list of polynomial score moments these values then tend to
their Gaussian counterparts by domination, while (2) still fails.
This isolates the need for information about where dissipation
occurs if this particular transfer is used. It is not a calibrated
solution or a counterexample to uniqueness under (H), (L), (C).
The proof is analytical without Lean verification.

[A one-sided reference flux test](REFERENCE_FLUX_GRID.md) derives the interval comparison from signed local Fokker–Planck residuals.
