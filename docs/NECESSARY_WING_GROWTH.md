# Necessary growth of the conditional mean in both price wings

## Result and correction

Let a calibrated weak solution from $(x_0,y_0)$ have log-price
variance $A=aV/m$, drift $-A/2$, and factor drift $b$ and
volatility $\eta$. Assume (H), real factor, $0<\eta_-\le\eta\le
\eta_+$, $|b|\le C(1+|x|+|y|)$, and $|\rho|\le\kappa<1$.
The conditional mean $m$ is positive finite almost everywhere.
Suppose
$$
 V(t,x,y)\ge c e^{\gamma y}\quad(y\ge y_*),\qquad \gamma>0
$$
uniformly in time and price. For either sign $e=\pm1$ set
$$
 M_e(T,R)=\operatorname{ess\,sup}
 \{m(t,x):0<t<T,\ -1<e(x-x_0)<R\}.
$$
There exist $d>0$, $T_0>0$ and $R_0<\infty$ such that
$$
 M_e(T,R)\ge \exp(d R)
 \quad(0<T\le T_0,\ R\ge R_0,\ e=\pm1). \tag{1}
$$
This is an essential supremum on a space-time region. It is not
a pointwise lower bound at a strike or at a fixed date.

In particular the bounded-mean comparison hypotheses cannot hold
for $V=e^y$ or $1+e^y$ here. In the fixed-center weighted reference
tests the reference upper mean bound follows from the reference
estimates themselves, even if deleted as an explicit assumption.
The affine moving scale $m\asymp e^{c(x)}$ with affine $c$ is
also impossible since it is bounded above on one of the two
regions. Thus these coefficient examples do not give nonvacuous
uniqueness applications of those criteria. The argument does
not contradict calibrated existence or disprove uniqueness.

## 1. An upper bound for price excursions

Under the original law $\mathbb P$, calibration gives
$E\int_0^T A\,dt\le a_{\max}T$. Thus the price martingale
part is square integrable and $X_t$ is a supermartingale.
For the negative direction $\exp(-\lambda(X_t-x_0))$ is a
submartingale by conditional Jensen. For the positive direction
$\exp(\lambda(X_t-x_0))$ is a nonnegative local submartingale
for $\lambda\ge1$. To justify the maximal bound in the latter
direction one needs an additional argument since a nonnegative
local submartingale need not be a submartingale.

Here $S=\exp(X-x_0)$ is a nonnegative local martingale whose
one-time expectations are one by the calibrated scalar marginal
and bounded scalar variance. It is therefore a true martingale.
Conditional Jensen gives the required submartingale property of
$S^\lambda$. Both terminal exponential moments are bounded by
$\exp(a_{\max}T(\lambda^2+\lambda)/2)$ by the scalar marginal.
Doob's inequality with $\lambda=R/(2a_{\max}T)$ gives, after
decreasing $T_0$ and increasing $R_0$,
$$
 \mathbb P(\sup_{t\le T} e(X_t-x_0)\ge R)
 \le \exp(-c_1 R^2/T) . \tag{2}
$$

## 2. A change of law of controlled entropy

Fix the sign, take a large number $K\ge1$ and a small $d>0$,
and suppose $M_e(T,R)<e^{dR}$. Choose
$$
 H=H_0+(dR+\log K)/\gamma
$$
where $H_0$ is fixed large enough that on $|Y-H|\le1$,
while the price lies in the indicated interval,
$A\ge 2K$. This follows from the multiplier bound and $a_{\min}>0$.
The almost-everywhere bound suffices by occupation under the
original law and equivalence of the changed law.

Write the Brownian drivers as $W$ and
$\rho\,dW+\sqrt{1-\rho^2}\,dW'$ in differential form, with
$W,W'$ independent. Let $p(t)$ move linearly from $y_0$ to $H$
over $[0,T/2]$ and stay there. Stop at the first of time $T$,
exit of the oriented price from $(-1,R)$, factor deviation
$|Y-p|\ge1$, or accumulated price variance $\int_0^t A=KT$.
Up to that stopping time prescribe the Brownian shifts
$$
 u_1=e\,\frac{2R}{KT}\sqrt A,\qquad
 u_2=\frac{(p'-b)/\eta-\rho u_1}{\sqrt{1-\rho^2}},
$$
and zero thereafter. Their total squared integral is bounded
pathwise by
$$
 C\left[\frac{R^2}{KT}+\frac{(H-y_0)^2}{T}
            +T(1+R^2+H^2)\right]. \tag{3}
$$
The constant is independent of $K,d,R,T$. The clock cutoff pays
for the first shift even without a lower bound on $m$.
Novikov holds for each choice of parameters. Under the tilted
law $\mathbb Q$ the drivers minus the integrated shifts are
Brownian, and $\mathrm{KL}(\mathbb Q\Vert\mathbb P)$ is at most
half the bound (3).

## 3. Hitting one chosen wing

Under $\mathbb Q$ the stopped factor deviation from the stopped
path $p$ is a martingale of bracket at most $\eta_+^2 T$.
The stopped oriented price is a martingale of bracket at most
$KT$ plus $(2R/(KT)-e/2)$ times its stopped variance clock.
For fixed $K$ take $T_0$ sufficiently small that with probability
at least $3/4$ both stopped martingales stay in $(-1/2,1/2)$
by the $L^2$ maximal inequality. For large $R$ the price drift
in clock time is positive. Thus on this event the factor cannot
exit its tube and the price cannot leave at the wrong endpoint.
Unless the price hits $R$, the variance clock must reach $KT$
by time $T$, since $A\ge2K$ throughout the second half up to
stopping. At clock $KT$ the oriented price would be at least
$2R-KT/2-1/2>R$. Hence the event in (2) has $\mathbb Q$ probability
at least $3/4$.

Binary entropy contraction and (2) now give
$$
 \tfrac34 c_1R^2/T-\log 2\le
 \mathrm{KL}(\mathbb Q\Vert\mathbb P).
$$
Divide (3) by $R^2/T$. First take $K$ large to make the
$C/K$ contribution small, then $d$ small for the term in
$d^2/\gamma^2$, then $T_0$ small for the drift cost and the
martingale estimates. Finally take $R_0$ large to absorb all
remaining terms including $\log K/R$. The upper and lower bounds
contradict each other, proving (1).

## 4. General unbounded high plateaus

The same argument rules out a finite uniform upper bound for
$m$ on either entire wing whenever for every $L$ one can find a
finite factor center $H$ with $V\ge L$ throughout $|y-H|\le1$
uniformly in price and small time. Given such a mean bound, fix
$K$ first, then choose $H$ for that $K$ and bound. The factor
travel cost divided by $R^2/T$ vanishes as $R$ tends to infinity.
No exponential growth rate is needed for this qualitative result.

For the fixed-center hypotheses with an exponential weight, the
uniform upper bound on $n=R(V)$ follows near zero by splitting
into a bounded neighborhood of the initial label and its complement.
On the complement $|Z|$ is bounded below and Cauchy-Schwarz uses
the weighted $ZR$ bound and square integrability of $V$ divided
by the chosen weight. The strip estimates give the same conclusion
away from zero. This explains why dropping just the competitor
upper test does not remove the obstruction.

This proof is analytical without Lean verification. It identifies
a failure of sufficient hypotheses, not a counterexample to
nonlinear uniqueness under (H), (L), (C).

[The exponential initial profile](HYPERBOLIC_MEAN_TRACE.md) identifies the only possible continuous local mean limit for constant factor volatility and correlation.
