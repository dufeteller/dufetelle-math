# A critical integral criterion for the reference kernel

This alternative to [uniform continuity](FACTOR_RESOLVENT.md) only uses
integral bounds for scalar conditional averages. It is not a deduction
from the basic integrated entropy dissipation. The additional exponent
and the other assumptions are specified below.

[CriticalProxy.lean](../LSV/Calibration/Comparison/CriticalProxy.lean)
checks the scalar quotient and reciprocal rules after expansion, the
sixth moment inequality and the cubic absorption estimate. Distributional
chain rules, regularization and the PDE proof below are analytical.

## Criterion

Keep the real-line, bounded uniformly elliptic coefficient assumptions,
point initial price, common initial factor law with finite second moment
and scalar density bound of the factor resolvent note. In particular
$b,V,d,\rho$ are uniformly Lipschitz in the factor, $d$ is uniformly
Lipschitz in price and $|\rho|\le\kappa<1$. Use the normalized $V$.
For one reference solution let $P_{t,x}$ be its conditional factor law
and $\mathcal N$ the set where $V$ varies in the factor.

Suppose the second-moment tails of these laws vanish uniformly on
$\mathcal N$. Assume for each smooth compactly supported factor test
$\varphi$ that its conditional average $m=\int\varphi\,dP_{t,x}$
on $\mathcal N$ admits a bounded extension to the time-price strip with

$$
m_x,\ B\in L^3(dt\,dx),\qquad C\in L^{3/2}(dt\,dx),\qquad
m_t=\partial_x B+C
$$

in distributions. For the construction it suffices to have these
extensions for the finitely many partition functions used below, with
nonnegative values and sum at most one everywhere. One may always
enforce the latter property by taking the extensions from an actual
common probability kernel, as in the local test below. For arbitrary bounded extensions,
convolve nearest-point projection onto the simplex with a smooth
probability mollifier. The resulting smooth simplex-valued map is
uniformly close to the identity on the simplex. Composition preserves the stated class by the chain
rule below.

Under these conditions all calibrated weak solutions with the same
data have identical path laws.

## Constructing the weight

Use the factor resolvent $K_l$ and fix $l$ large before choosing a
small error. As in the factor resolvent proof, the map
$y\mapsto k_l(\cdot-y)$ is continuous in $L^2(W\,dy)$, $W=1+y^2$,
with norm at most $C_l(1+|y|)$. Approximate $K_lP$ by a finite
mixture. On a large compact factor interval take a smooth nonnegative
partition of unity with small supports and sum at most one globally.
Use the remaining mass as a fallback Cauchy density $s_0=1/(\pi W)$.
Each center kernel is first smoothed by convolving its point input
with a compact smooth probability. The resulting component and its
derivative are bounded by a fixed multiple of $1/W$. The uniform
second-moment tails control the error outside the partition interval
by Jensen. The compact translation estimate inside, the accuracy of
the extensions and the smoothing radii therefore give an arbitrarily
small uniform $L^2(W)$ error on $\mathcal N$. All components retain
the one-sided shift bound of the factor resolvent note.

For tolerance $\tau$ in this approximation, mix the result with
$\tau s_0$ retaining coefficient $1-\tau$ on the mixture. This gives
a density $s$ comparable to $1/W$ with $w=1/s$ comparable to $W$.
The $L^2(w)$ error is $O_l(\sqrt\tau)$ uniformly on $\mathcal N$.
As before $\|K_l\|_{L^2(w)}\le2$. Thus the price and covariance errors
can be made strictly smaller than the ellipticity reserve.

Since $s$ is a finite combination of fixed profiles, the derivative
bounds on the finitely many coefficients give
$|w_y|\le C_0 w$ and, for a single nonnegative $H\in L^3(dt\,dx)$,

$$
|w_x|+|B_w|\le H w,\qquad
w_t=\partial_x B_w+C_w,\qquad |C_w|\le H^2 w .
$$

Indeed if $s_t=\partial_x B_s+C_s$ then
$B_w=-B_s/s^2$ and $C_w=-C_s/s^2-2B_s s_x/s^3$.
For a smooth function $F$ of bounded section averages the corresponding
rule is $B_F=\sum F_i B_i$ and
$C_F=\sum F_i C_i-\sum F_{ij}(m_j)_x B_i$.
Convolution in the price and time variables on interior strips proves
the identities, by strong convergence of the derivatives and fluxes
in their stated spaces and bounded convergence of the smooth coefficients.
The estimates for the reciprocal use the uniform lower bound on $Ws$.

## Avoiding an operator bound with a rough price weight

Use a different price primitive from the factor resolvent note. Multiply
the signed factor-smoothed joint difference and all its fluxes by
$e^{-\lambda x}$ and denote the results by $f,J_l,Z_l$ as before.
Let $R=(\partial_x+\lambda)^{-1}$ and $v=Rf$. The price derivative
before conjugation becomes $\partial_x+\lambda$, so it cancels $R$
exactly. In particular the mixed flux no longer requires a contraction
estimate with the rough price weight. With the notation of that note,

$$
2v_t=(\partial_x+\lambda+1)J_l+
\partial_y\{d v_y-R(d_x v_y)+R L_f+2Z_l\},
\qquad L_f=K_l(d_y f)-2bf+2B_l(b_y f).
$$

The previously used scalar correction $m$ in the flux formulas must
also be multiplied by $e^{-\lambda x}$. All section estimates are
homogeneous and unchanged. Here $R$ has norm at most $C/\lambda$ in
$L^2(w)$ simply by comparison with $W$, independent of the slope of
the weight. Choose $\lambda$ large after fixing the mixture.

For clarity, the exponential factor preserves the preliminary estimates.
For either law the price drift and volatility are bounded. Conditional
on the initial state, all price exponential moments are uniformly
bounded on the finite strip by the exponential martingale estimate.
The factor displacement has uniformly bounded conditional fourth moment
by bounded coefficients. Thus
$\sup_t\mathbb E[e^{-\alpha X_t}W(Y_t)]<\infty$ for every fixed
$\alpha>0$, using the initial second moment for the initial term.
This and $\|q_t\|_\infty\le C/\sqrt t$ bound the smoothed fields and
fluxes in $L^2(W\,dt\,dx\,dy)$. For the estimate of $v_y$, apply the
scalar factor marginal argument to the positive measure
$\mathbb E[e^{-\lambda X_t}1_{Y_t\in dy}]$. Its drift flux now has
coefficient $b-\lambda c$ and it has a source with coefficient
$(\lambda^2+\lambda)A/2$. Both are bounded for fixed $\lambda$,
and the variance bounds are unchanged. The additional smoothed source
in the scalar resolvent test is bounded by the same product of the
energy norm and the density norm as the drift. Cutoffs in price are
justified by the preceding exponential moments. The same proof gives
$v_y\in L^2(W)$ in space-time. The zero initial trace is inherited
from the difference. Equivalently test first with compactly supported
functions before the conjugated resolvent and extend by density using
the exponential moment bounds.

## Critical absorption

Put $X(t)=\|\sqrt A G\|_w$, $Y(t)=\|\sqrt d\,v_y\|_w$ as in the
factor resolvent proof and $V_0(t,x)=\|v(t,x,\cdot)\|_{L^2(W\,dy)}$.
The weighted identity gives on a slab $I=[a,b]$ starting from zero

$$
\mathcal E_I=
\sup_{t\in I}\|v(t)\|_W^2+
\int_I(X^2+Y^2)\,dt
\le C_1\int_{I\times\mathbb R}(1+H^2)V_0^2\,dt\,dx .
$$

Here and below use an essential supremum. To see the new terms,
the price pairing equals
$-\int wf J_l+\int ((2\lambda+1)w-w_x)v J_l$.
The new weight derivative contributes
$\int C_w v^2-2\int B_w v v_x$ with $v_x=f-\lambda v$.
The terms involving $H$ are therefore bounded by Young's inequality
with an arbitrarily small fraction of $X^2$ and the displayed loss.
All other absorption steps are those of the factor resolvent note,
using the exact mixed derivative cancellation and $R$ bound above.
In particular the smooth scalar covariance correction is differentiated
only in the factor variable.

For the rough identity use first a smooth time-price convolution of
$w$ on interior strips, truncating in the factor by smooth cutoffs.
The unweighted-in-price Hilbert triple for $\sqrt W v$ gives a continuous
$L^2$ trace, since the displayed equation consists of spatial divergences
and square-integrable lower terms after multiplication by $\sqrt W$.
Thus $V_0\in L^6(dt\,dx)$ by the estimate below before any absorption.
The weight terms pass by Hölder with exponents $3,6,2$ and $3/2,3$.
More explicitly, after division by $W$ all weight coefficients are
uniform limits in the factor variable of continuous functions on the
compactified line for the chosen profiles (at either end the Cauchy
part dominates). Standard mollification thus converges locally in
the corresponding Bochner spaces, also globally for the derivative
terms by their integrable bounds. Factor cutoff errors vanish by the
weighted square estimates. Pass to almost every pair of endpoint dates,
then to a zero-trace initial endpoint by comparability to $W$.

The norm derivative satisfies $|(V_0)_x|\le\|v_x\|_{L^2(W\,dy)}$.
The one-dimensional estimate $\|V_0\|_\infty^2\le2\|V_0\|_2\|(V_0)_x\|_2$
at each time gives

$$
\int_{I\times\mathbb R}V_0^6
\le 4\sup_I\|v\|_W^4\int_I\|v_x\|_W^2
\le C_2\mathcal E_I^3 .
$$

Consequently $\mathcal E_I\le C_3(|I|+\|H\|_{L^3(I\times\mathbb R)}^2)
\mathcal E_I$. A finite time partition makes the factor less than one
on each slab. This proves equality at every date as before. For the
cylinder induction restart with a fixed denominator and the time-independent
weight $W$. The commutator bound for $K_l$ is uniform for $l\ge1$
by the exponential kernel and polynomial weight. Choose $l$ large
again. No reference regularity or marginal matching is needed at this
linear stage. Domination by the original positive laws preserves the
preliminary estimates, so path laws agree.

## Relation to the entropy estimates

For example suppose the nonlinear region is contained in the interior
of a compact time-price rectangle away from zero, where $q$ is bounded
above and below and $q_x\in L^3$. Assume $V_x$ bounded there and
the reference conditional densities have weak price derivatives with

$$
I(t,x)=\int |\partial_x\log P_{t,x}|^2 P_{t,x}\,dy,\qquad
\int I(t,x)^{3/2}\,dt\,dx<\infty .
$$

Use the usual weak Fisher convention $\partial_x P=P\,\partial_x\log P$.
For a smooth compact test let $n=qm$. The forward equation gives
$n_t=\partial_x B+C$ with

$$
2B=(\partial_x+1)\int \varphi A p_2\,dy-2\int\varphi' c p_2\,dy,
\qquad 2C=\int (2b\varphi'+d\varphi'')p_2\,dy .
$$

Here $A,c$ are the reference coefficients. Differentiating the normalized
ratio in the first integral gives $|B|\le C_4(1+|q_x|+\sqrt I)$ by
Cauchy-Schwarz, with $C$ bounded. Also $|m_x|\le C_4\sqrt I$.
Writing $q_t=\partial_x D$ with $D=(\partial_x+1)(aq)/2$ gives

$$
m_t=\partial_x((B-mD)/q)+(C+m_x D)/q+(B-mD)q_x/q^2 .
$$

These quotient rules follow by local convolution since the denominator
stays positive. A smooth cutoff equal to one on the nonlinear region
gives the extensions. Uniform second-moment tails there remain required.

The gap is explicit. Ordinary square-integrable price scores give
$\int I<\infty$ on such a rectangle. This computation asks for
$\int I^{3/2}<\infty$ or the corresponding weaker bounds on the finite
test fluxes. The critical estimate cannot simply use an $L^2$ coefficient
in place of $L^3$: for a fixed nonzero smooth compact bump $v$ and a
smooth bump $H$ overlapping it, rescale to
$v_\epsilon=\epsilon^{-1/2}v(t/\epsilon^2,x/\epsilon)$ and
$H_\epsilon=\epsilon^{-1}H(t/\epsilon^2,x/\epsilon)$, translating inside
the strip. The supremum of the squared spatial norm, the integrated
squared spatial derivative and $\int H_\epsilon^2 v_\epsilon^2$ stay
constant, but $\int H_\epsilon^2=O(\epsilon)$. This tests the absorption
inequality only. It is not a counterexample to the calibrated equation.
