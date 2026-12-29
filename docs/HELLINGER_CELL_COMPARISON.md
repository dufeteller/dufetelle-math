# A homogeneous comparison bound for the calibrated means

Use the hypotheses of [positive-time cells](FINITE_TIME_CONDITIONAL_CELLS.md).
At a fixed small time write $P_i(x)$ for the conditional laws, $q$
for the common price density and $H$ for their Hellinger distance
with convention $H^2=\int(\sqrt{dP_1}-\sqrt{dP_2})^2$.
Put $f=\sqrt q H$, $l=x-x_0$. No factor densities are needed.
On any union $U$ of disjoint cells of length $2\sqrt t$ with
centers in the range of the linked estimate, assume $f\in H^1$
on each cell. Then for each $\epsilon>0$,
$$
 \int_U q|m_1-m_2|^2\,dx
 \le \epsilon t^2\int_U |f'|^2\,dx+
 C_\epsilon t\int_U f^2\,dx+C\int_U l^4 f^2\,dx . \tag{1}
$$
In particular this bound has no additive trace error. The constant
on the fourth power is independent of the derivative tolerance.
It also allows the local exponential square growth of the multiplier.

## Proof

Let $y_c=y_0+k_t l$ and $v_c=V(t,x,y_c)$. Conditional
Cauchy-Schwarz against the sum of the two measures gives
$$
 |m_1-m_2|^2\le 2H^2 W,\qquad
 W=\sum_i P_i[(V-v_c)^2].
$$
On a cell $I$ centered at displacement $z$, with the threshold
$A=C(z^2+\sqrt t)$ of the linked theorem, we have
$$
 W(x)\le C(l^4+t)+R_I(x),\qquad
 R_I\ge0,\quad\int_I R_I\,dx\le Ct |I| . \tag{2}
$$
Indeed on $|Y-y_0|\le1/2$ use local Lipschitz continuity and
$|Y-y_c|^2\le 2A^2+2(|Y-y_c|-A)_+^2$.
The conditional expectation of the excess square has cell average
at most $Ct$ by integration of (1) there. The omitted factor tail
has exponentially small cell average even with the squared multiplier
by the last paragraph of the same proof. Include both nonnegative
remainders in $R_I$. Finally $z^4\le C(l^4+t^2)$ on $I$.

The one-dimensional estimate
$$
 \sup_I f^2\le |I|^{-1}\int_I f^2+
 2\|f\|_{L^2(I)}\|f'\|_{L^2(I)}
$$
follows by integrating the derivative from a point below the average.
Thus the remainder costs at most
$Ct\|f\|_2^2+Ct^{3/2}\|f\|_2\|f'\|_2$ per cell.
Young's inequality and summation prove (1).

## Global version for bounded multipliers

If $V$ is globally bounded, use a grid of full cells covering a
fixed neighborhood of $x_0$ and lying inside the allowed range.
On the complement $|m_1-m_2|^2\le C H^2$ and $|l|$ is bounded
below uniformly. Thus (1) holds globally with $l^4$ replaced by
$\min(l^4,1)$, adjusting constants. In particular with
$e=\int f^2\in(0,2]$, $D_f=\int |f'|^2$,
$$
 \int q|m_1-m_2|^2\le \epsilon t^2 D_f+
 C_\epsilon t e+C e\min\{1,t^2(1+\log(2/e))^2\}. \tag{3}
$$
Indeed $f^2\le2q$ and the scalar Gaussian tail implies
$\int_{|l|>u} f^2\le\min(e,C\exp(-c u^2/t))$.
Integrating against $4u^3du$ split at
$u^2=(t/c)\log(C/e)$ with $C\ge 2$ gives the claim.
For $e=0$ the means agree almost everywhere. Alternatively if
$e\ge\exp(-1/\sqrt t)$ the last term is already $O(te)$.

## What this gives for an energy argument

For example, suppose in addition a nonnegative absolutely continuous
energy $E$ satisfies $e\le E$ and
$$
 E'+\kappa D_f\le A(t) E+ B t^{-2}\int q|m_1-m_2|^2,
 \quad \kappa>0,\quad B>0 .
$$
Taking $\epsilon=\kappa/(2B)$ absorbs the derivative contribution.
On any interval with $0<E\le1$, using monotonicity of
$u(1+\log(2/u))^2$ for $u\le 2/\mathrm e$ and bounded ratios on
$[2/\mathrm e,1]$, one gets
$$
 E'+\tfrac12\kappa D_f\le
 [A(t)+C/t+C\min\{t^{-2},(1+\log(2/E))^2\}]E .
$$
This illustrates the remaining obstruction. The displayed energy
hypothesis is additional. In particular $D_f$ differentiates the
price weight as well as the conditional distance and cannot simply
be identified with a relative Fisher dissipation. Even with this
hypothesis, a function $\exp(-c/t)$ for a suitable $c>0$
can obey the resulting scalar upper inequality with $A=0$ and
zero derivative cost if the squared-log coefficient is sufficiently
large (for example take $c=1$ and coefficient at least one).
The bound alone does not force uniqueness from zero trace.
This is an analytical estimate without Lean verification.

[Local absorption](LOCAL_HELLINGER_ABSORPTION.md) removes the quartic term on a small interval and avoids differentiating the price density.
