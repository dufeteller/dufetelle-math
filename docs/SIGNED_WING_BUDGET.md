# Signed endpoint control on intrinsic wing intervals

Keep the hypotheses of [variance budget](VARIANCE_BUDGET_WINGS.md).
Use fixed base coordinates on $3/4\le u\le1$, $1/R\le w\le1$.
Set $P=R/w$, $L_*=\log(e_{\rm Euler}+R)$. Use a spatial weight
$\psi=\beta^4$ with the same inner and outer prices as in that
note, and write $[F]=w^{-1}\int\psi F\,dl$. Define
$$
 H_*=[H],\quad M_*=[n],\quad I_*=[I],\qquad
 V_*=[aB^2\operatorname{Var}_f(V)/n].
$$
All constants below are uniform in the terminal date and center.
The relevant endpoint representatives are absolutely continuous
on compact positive intervals by the weak testing assumptions.

## 1. Differential budget

Almost everywhere one has
$$
 |2M_*'-V_*|\le K(P+\sqrt{I_*}),\qquad
 H_*'+c I_*\le K(P L_*+ R L_*\sqrt{V_*}). \tag{1}
$$
In particular there is **no inverse time-window length** in
these remainders. For the first inequality repeat the multiplier
test without any time cutoff. The terms containing $T_l,D_l$
without an available coefficient derivative are bounded by
$K[1+\sqrt I]$. All derivatives falling on the price cutoff
cost at most $K(w^{-2}+R/w)$, which is $O(P)$.

Here are details for the instantaneous entropy estimates in the
second inequality. They also hold on $1/2\le u\le1$ with adjusted
constants under the same score decomposition there. At each regular
date the unweighted price average of $\int f\log^2(1+z^2)dz$
over the outer interval is at most $K L_*^2$ by the scalar lower
bound and Gaussian factor moment of the automatic-window proof:
the averaged second moment is at most $K(1+R^2+|\log w|)$.
The slice supremum estimate and the polynomial floor give
$$
 [U]\le K\big(L_*^2+\log^2(e_{\rm Euler}+I_*)\big),\qquad
 w^{-1}\int\sqrt\psi(1+\sqrt U)\,dl
 \le K(L_*+\log(e_{\rm Euler}+I_*)).
$$
In the second formula integrate only on the outer interval.
Use Jensen with the measure proportional to $\psi\,dl$ in the
first inequality, then Cauchy–Schwarz for the second.

In the entropy test of Section 3 of the variance budget note,
retain the term with $\mu=\int T f_l/f$ before Young:
its large coefficient costs $K\sqrt{V_* I_*}$ plus a bounded
multiple of $\sqrt{I_*}$. Terms with one or two cutoff derivatives
and a transported entropy cost at most
$KP(L_*+\log(e_{\rm Euler}+I_*))$ since
$|\psi'|\le K\sqrt\psi/w$, $|\psi''|\le K\sqrt\psi/w^2$.
The differentiated $H_0$ term and the bounded drift remainder
cost at most a small Fisher multiple plus
$K(1+[U]+w^{-1}(L_*+\log(e_{\rm Euler}+I_*)))$.
The leading clock covariance costs $KR\sqrt{V_*[U]}$.
These estimates follow from the same spatial integrations as in
the parent note, now at one date. Absorb the mixed Fisher term
using $V_*\le KR\sqrt{V_*}$ since $V_*\le KR^2$.
To absorb the logarithms use
$$
 D\log(e_{\rm Euler}+x)\le\epsilon x+
 K_\epsilon D\log(e_{\rm Euler}+D),\qquad D=P+R\sqrt{V_*}\le KR^2,
$$
and $\log^2(e_{\rm Euler}+x)\le\epsilon x+K_\epsilon$.
This proves (1).

Also $0\le H_*\le K L_*$ on $[3/4,1]$. Indeed the instantaneous
log estimate gives $H_*\le K(L_*+\log(e_{\rm Euler}+I_*))$.
For large $R$ take a preceding interval of length $c/R^2$.
The automatic-window estimate there (rebase at its right endpoint,
using comparable units and a fixed enlargement of the price cutoff)
gives some date with $I_*\le K R^2 L_*$. Propagate the entropy
upper bound from that date by (1), using $V_*\le KR^2$.
For bounded $R$ take the same sufficiently small $c$.
Equivalently the scalar differential inequality
$H_*'\le K R^2 L_*-c'\exp(H_*/K-K L_*)+K'$
gives the bound after a fixed positive buffer without using a
chosen initial trace. The latter argument uses the decomposition
also on the buffer, available from the scalar bridge estimate.

## 2. Endpoint tradeoff

For every $\lambda\ge1$ multiply the first relation in (1)
by $\lambda$ and subtract the mean derivative from the second.
Young's inequality gives
$$
 (H_*-2\lambda M_*)'+c' I_*+\tfrac{\lambda}{2}V_*
 \le K\big(P(L_*+\lambda)+\lambda^2+R^2 L_*^2/\lambda\big). \tag{2}
$$
Thus on any interval $[s,t']$ of length $d$ the integrated cost
is bounded by the right side times $d$ plus precisely
$$
 H_*(s)-H_*(t')+2\lambda(M_*(t')-M_*(s)).
$$
The signs are essential. For example with $d\le A/R^2$,
fixed $w>0$ and $\lambda=L_*^3$, the integrated remainder
is $O_{A,w}(1/L_*+L_*^3/R+L_*^6/R^2)$.
Hence on any such sequence as $R\to\infty$, a positive entropy
drop $o(1)$ and positive mean increment $o(L_*^{-3})$ suffice
for $\int I_*\to0$. This controls an **integral**, not its time
average. Neither small endpoint increment is assumed automatic.

## 3. Counting exceptional intrinsic intervals

On a block of length at most $w/R$ within $[3/4,1]$, choose
$\lambda=L_*\sqrt{Rw}$. The endpoint bounds and (2) imply
$$
 \int_{\rm block} I_*\le K L_*\sqrt{Rw}.
$$
Indeed $P w/R=1$, $R^2 L_*^2 w/(R\lambda)=\lambda$ and
$\lambda^2 w/R=L_*^2 w^2\le K\lambda$.
The first relation of (1) separately gives
$\int_{\rm block} V_*\le K$ since the mean is bounded and
$\sqrt{(w/R)L_*\sqrt{Rw}}$ is uniformly bounded.

For disjoint intervals of length $R^{-2}$ in that block, at
most $K L_*\sqrt{Rw}/\epsilon$ can have integrated $I_*$
above $\epsilon$, and at most $K/\epsilon$ can have integrated
$V_*$ above $\epsilon$. Thus on full blocks tiled up to one
interval the Fisher exceptional fraction tends to zero whenever
$Rw/L_*^2\to\infty$. This is a counting statement; a prescribed
terminal interval could still be exceptional. Even on good
intervals the required shrinking Fisher **average** is stronger.
The argument does not prove the general uniqueness objective
or supply a Lean certificate.
