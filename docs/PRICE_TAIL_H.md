# An interval mass comparison under the full price hypothesis (H)

[Local rise](LOCAL_RISE.md) replaces spatial gradient decay by local space and time controls.

## Conditional theorem

In [first moment balance](WING_BALANCE.md) remove the lower price
score condition entirely. Keep the extra solution, reference score,
bounded coefficient, smooth multiplier and initial assumptions of
that theorem. Strengthen its conditional moment gradient condition to
$$
 |n_x|+|w_x|\le C_{a_*}t^{-\gamma}(1+|x-x_0|)^{-2},
 \quad |x-x_0|\ge a_*,\qquad 0\le\gamma<1/2
$$
for every $a_*>0$ at sufficiently small times. Then the original
trajectory laws coincide. The target needs only (H), with no time
regularity beyond measurability and no spatial separability.
The decay assumption concerns the two conditional moments of the
reference law. It is not inferred from the primitive model.

## A short transition estimate

Orient the price in either outward direction. Its scalar calibrated
marginal is represented by a one-dimensional SDE with bounded drift
$b$, positive diffusion $\sigma$ bounded above and below, both
uniformly spatially Lipschitz and measurable in time. Start at any
time and position, translate that position to zero and denote the
displacement after duration $\tau$ by $X_\tau$. Fix $d>0$.
There are $k,\tau_0>0$ depending only on $d$ and the coefficient
bounds such that
$$
 \Pr(X_\tau\ge d+k\tau)\le\tfrac12\Pr(X_\tau\ge d),
 \qquad 0<\tau\le\tau_0 .
$$

First, $\Pr(X_\tau\ge d)\ge e^{-C_d/\tau}$ uniformly. Indeed the
martingale is a time-changed Brownian motion at a time in
$[c\tau,C\tau]$. Require Brownian position at $c\tau$ to be in
$[d+2,d+3]$ and subsequent increments up to $C\tau$ to stay above
$-1$. The Gaussian density and independent increments give the bound
for small $\tau$, including the bounded drift error.

For spatially smooth coefficients with bounded derivatives let
$M=\int_0^\tau\sigma(s,X_s)dW_s$ and let $f$ be a smooth increasing
cutoff from zero at $d$ to one at $d+k\tau$, with $f'\le2/(k\tau)$.
Use the identity
$$
 E[M f(X_\tau)]=E[f'(X_\tau)Z_\tau],\qquad
 dZ=(b_x Z+\sigma^2)ds+\sigma_x Z\,dW,\quad Z_0=0 .
$$
For clarity, add $\epsilon\sigma^2$ to the drift. Differentiating
the perturbed solution at zero gives the stated linear equation.
Indeed the difference is $O(\epsilon)$ in supremum $L^4$ by
the Lipschitz estimates and Gronwall. Subtract the linear equation
from the difference quotient and use bounded second derivatives
of the smooth approximants and the same estimate in $L^2$ to
obtain convergence. Alternatively computing the perturbed expectation
by Girsanov gives density $\exp(\epsilon M-\epsilon^2\int\sigma^2/2)$,
whose derivative is $M$ by bounded quadratic variation.

If $N=\int\sigma_x\,dW$, variation of constants yields
$0\le Z_\tau\le C\tau\exp(C\tau+2\sup_{s\le\tau}|N_s|)$.
For fixed $K$ on the event $\sup|N|\le K$ this is at most
$C_K\tau$. On its complement the expectation of $Z_\tau$ is at
most $C\tau e^{-cK^2/\tau}$ by the martingale maximal tail and
Cauchy-Schwarz, with constants uniform over the approximants.
On the support of $f$, $M\ge d/2$ for small times. Consequently
$$
 (d/2)\Pr(X_\tau\ge d+k\tau)
 \le (2C_K/k)\Pr(X_\tau\ge d)+(C/k)e^{-cK^2/\tau}.
$$
Choose $K$ first so $cK^2>C_d$, then $k$ sufficiently large.
The claimed half bound follows. Spatial mollification preserves
uniform constants and gives convergence of terminal states in
$L^2$ by the Lipschitz estimate. Terminal threshold atoms are absent:
for instance freeze $\sigma(s,X_s)$ at $X_{\tau-\epsilon}$ in the
last $\epsilon$ units, retaining the time dependence and dropping
the drift there. The conditional Gaussian has variance at least
$c\epsilon$, and the terminal mean square approximation error is
$O(\epsilon^2)$ by Itô isometry. An interval of radius
$\epsilon^{3/4}$ about any point thus has vanishing probability
by Chebyshev and the Gaussian density bound. This justifies passage
to the original coefficients.

## Uniform outward tail drop

Let $Q_t(l)$ be the probability of outward displacement at least $l$
from $x_0$. For $l\ge a_*$ stop at the first hit of $l-d$ with
$d=a_*/2$. Given the hitting time, the remaining duration
$\tau\le t$ and the remaining coefficients fit the short transition
estimate. Every terminal point beyond $l$ requires this hit.
By the strong Markov property of the time-space SDE,
$$
 Q_t(l+kt)\le Q_t(l)/2
$$
for all small $t$. This argument resets the estimate at a fixed
distance from the target, so the constants are independent of $l$.

In a block $[l,l+4h]$ with $h/t$ sufficiently large, the first
quarter has mass at least $Q_t(l)/2$ and the last at most
$2^{-\lfloor3h/(kt)\rfloor}Q_t(l)$. Comparing points of density
above and below the respective averages as in
[price blocks](PRICE_BLOCKS.md) gives
$$
 \int_{\rm block}|(\log q)_x|^2dx\ge c_{a_*} h/t^2 .
$$
Unlike the separable estimate this has no squared radius gain.

## Recovering the variance test

On $s<t<2s$ the unchanged balance estimate for
$D=w-n\ge0$ gives on each outward annulus $R\le |x-x_0|\le2R$
with $R\ge a_*$
$$
 \iint_{\rm slab,annulus}\ell^2 D\le C_{a_*}(R^2+s^{-\gamma}).
$$
Here a detail is needed: the cutoff flux still costs $O(R)$
plus $O(s^{1-\gamma})$, the terms involving moment gradients cost
$O(s^{-\gamma} R^2/(1+R)^2)$, and the term with bounded $G$
costs $O(R^2)$. Thus the precise bound used below is
$C_{a_*}(R^2+s^{-\gamma})$.
Choose $\gamma<b<1/2$ and $h=\sqrt s\, R$ for $R\le s^{-b}$.
A block containing a maximizer fits, and the variation of $D$
there is at most $C s^{1/2-\gamma}R/(1+R)^2$.
The block lower estimate gives, after averaging in time,
$$
 \operatorname{avg}_{[s,2s]}\sup_{\rm annulus}D
 \le C_{a_*}\big(s^{1/2-\gamma}+s^{1/2}R+s^{1/2-\gamma}/R\big).
$$
Summing over dyadic annuli to $s^{-b}$ still gives a quantity
tending to zero. Beyond that radius the total oscillation of $D$
on either ray is at most $C s^{b-\gamma}$ by integrating its
derivative. Comparison to the value at the cutoff therefore gives
vanishing slab averages of the supremum on the **whole** wing.
Since the conditional variance equals $nD$, this implies the
[averaged variance criterion](AVERAGED_VARIANCE.md) directly.
It identifies the one-time laws and then, by positive-strip
uniqueness, the original trajectory laws.

This is conditional on the additional estimates stated above.
Only scalar steps are represented by the accompanying Lean lemmas.
