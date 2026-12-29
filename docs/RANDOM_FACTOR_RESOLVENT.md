# Random initial factor, a single oscillation threshold, and an entrance obstruction

Use [inverse price mass](INVERSE_PRICE_MASS_RESOLVENT.md), retaining
its bounded elliptic coefficients, common order and fixed price start
$X_0=x_0$. Replace the deterministic initial factor by any common
initial probability law $\nu_0$ on the factor line. On one candidate
keep the uniform conditional centered moment of order $\beta>1/2$
with fixed bound $M$. In place of uniform spatial weak continuity
the following suffices: for some $\delta_0>0$,
$$
 d_{\rm BL}(\pi_{t,x},\pi_{t,l})\le\epsilon_*
 \quad\text{if}\quad R_x|l-x|\le\delta_0,\qquad
 R_x=\sqrt{1+|x-x_0|^2}. \tag{1}
$$
Use spatial versions on a full measure set of dates.
There exists a sufficiently small positive threshold depending on
the coefficient and common-order bounds, $\beta,M$ and the horizon,
independent of $\delta_0$. No oscillation limit as the distance
decreases is required. Under these hypotheses the joint path laws
are equal. This is conditional on (1), not an assertion that all
initial laws admit such a candidate.

## 1. Why one accuracy suffices

The cutoff comparison of balls in [weak metric](WEAK_CONTINUITY_RESOLVENT.md)
requires only a fixed small bounded-Lipschitz distance. The center
displacement of nearby profiles is then bounded in terms of the
moment bound alone. The family of unconditional factor laws is
tight by tightness of $\nu_0$ and bounded SDE increments. The
unconditional price laws are tight too. Hence at each regular
date a price in a fixed compact interval has conditional factor
mass at least half in a fixed compact interval. Chaining the
ball comparisons gives $|m(t,x)|\le C(1+R_x^2)$; the prefactor
can depend on $\delta_0,\nu_0$. Integrating the centered moment
bound against the price law and using its uniform polynomial
moments gives a uniform unconditional factor $\beta$ moment.
Fatou along regular dates descending to zero gives
$\int|y|^\beta d\nu_0<\infty$.

Choose the resolvent length, chi-square tolerance, mixture floor,
truncation and map smoothing as in the parent argument, using
only the local center displacement bound. For the mixture of
nearby conditional probabilities, the distance to the center
slice is at most $\epsilon_*$. The weighted tail and compact
kernel estimates in the weak metric note therefore meet the
required tolerance for all sufficiently small $\epsilon_*$.
Quantitatively, after fixing a factor truncation radius, compact
kernel tests cost at most a fixed multiple of $\epsilon_*$.
For the bounded uniformly continuous order score the corresponding
error is at most
$2\|U-U^\zeta\|_\infty+\|U^\zeta\|_{C_b^1}\epsilon_*$
using a fixed smooth approximation.

In the inverse mass proof choose the mass power $\alpha$ first
for the gradient absorption and Gaussian exponent, then $\xi$,
the mean multiplier $P$, and the smoothing accuracy $\zeta$.
All map constants are uniform under translations of the centers.
Now choose $\epsilon_*$ sufficiently small for the map accuracy
and for all coefficients of $H_+$ involving test oscillations
in Sections 3–4 there. Finally take the bump parameter
$\delta\le\delta_0$ small for the spatial variation of the score
itself. The price derivatives of the map use only the centered
bump tests, never derivatives of the conditional probabilities.
The constants multiplying $b^{-2}$ may depend on $\delta$.
This proves the same signed weight inequality without taking
the conditional oscillation to zero.

## 2. Strip estimates with fractional initial moments

Choose the polynomial floor exponent $1<p<2\beta$ and put
$\gamma=p/2$. On compact positive time-price boxes the weight
is bounded by $C_K(1+|y|)^p$. Minkowski for translates of the
resolvent kernel gives
$$
 \|S(q\pi_i)\|_{L^2(w\,dy)}
 \le C_K q\int(1+|y|)^\gamma d\pi_i(y).
$$
The same bound applies to bounded multiples inside the convolution
and the first kernel derivative. Squaring **after** Minkowski
avoids any requirement of a $p$ moment.

Let $Z_t^\pm$ be the unit positive and negative exponential tilts
of the factor noise from Section 1 of the weak metric note. Then
$$
 (1+|Y_t|)^\gamma\le C(1+|Y_0|)^\gamma(Z_t^++Z_t^-)
$$
by bounded drift and quadratic variation, since an exponential
dominates any fixed power of the increment. Weight the initial
law by $(1+|Y_0|)^\gamma$ divided by its finite expectation,
then apply either tilt. The initial weighting is measurable at
time zero and preserves Brownian increments. The exponentials
are true martingales also under this initial change. Each new
price law starts at $x_0$ with bounded drift and elliptic bounded
variance, hence has square integrable time-price density by the
scalar smoothing argument. Their sum times a fixed constant
dominates the right side above as a density. This verifies the
strip tests for both candidates, including the comparison law
without any conditional moment assumption on it.

Globally the uncorrected inverse mixture density is bounded by
$C(1+R_x^{2p}+|y|^p)$ by center growth. For the outward tail,
Minkowski bounds its unsquared norm by a constant times the sum
over the two laws of
$$
 E[(1+R_x^p+|Y_t|^\gamma)1_{\{\text{outward price event}\}}].
$$
Under each tilted, initially reweighted law the price drift and
volatility bounds still give Gaussian outward tails uniformly
in time. Thus the same Gaussian exponent can be fixed independently
of the spatial comparison radius and initial distribution, with
only prefactors depending on them. The small mass power, energy
trace, Osgood step and inversion of the parent argument follow.
For the fixed-mean restart, the dominated cylinder measures have
common initial state measure at the restart date, hence common
factor marginals by autonomy. The unweighted argument on positive
strips is unchanged. These steps distinguish equality at all dates
from equality on continuous path space.

## 3. Why the original continuity hypothesis matters at a random start

There is a genuine restriction if one demands the **vanishing**
modulus instead of (1). Suppose $V$ is continuous at the initial
time and price locally uniformly in the factor, with bounded
Lipschitz initial profile $v_0(y)=V(0,x_0,y)$. Then the vanishing
modulus of the spatial-only note forces
$$
 \operatorname{Var}_{\nu_0}(v_0)=0. \tag{2}
$$
This assertion uses only bounded ellipticity and continuity of the
processes, with no continuity of the target. To see it, write
$m=E v_0(Y_0)>0$, $Z=v_0(Y_0)-m$, $D_t=X_t-x_0$.
For each bounded Lipschitz test $\varphi$,
$\pi_{t,X_t}(\varphi)\to\nu_0(\varphi)$ in $L^1$ along regular
dates. Indeed compare to the center $x_0$ using concentration of
$X_t$, then average and use continuity of $Y$. In particular
$n(t,X_t)\to m$ in $L^1$, by boundedness and continuity of $V$.
Also
$$
 E[Z D_t^2]=o(t).
$$
Replace $v_0(Y_0)$ by $v_0(Y_t)$ using Cauchy–Schwarz and
$E D_t^4\le Ct^2$. Then condition on $X_t$ and apply the same
bound with the bounded conditional test converging in $L^2$.

Conversely Itô's formula with the bounded initial variable $Z$
gives, writing $a_s=a(s,X_s)$,
$$
 E[Z D_t^2]=
 \int_0^t E[Z a_s V(s,X_s,Y_s)/n(s,X_s)]ds+O(t^{3/2}).
$$
The drift remainder uses $E|D_s|\le C\sqrt s$. Replace $Z$ by
$v_0(Y_s)-m$, $V$ by $v_0(Y_s)$ and $n$ by $m$ at integrated
cost $o(t)$. The conditional test $(v_0-m)v_0$ converges to
$\operatorname{Var}_{\nu_0}(v_0)$ in $L^1$ by the preceding argument.
Thus along regular terminal dates
$$
 o(t)=\frac{\operatorname{Var}_{\nu_0}(v_0)}m
       \int_0^t E a_s\,ds+o(t),
$$
which proves (2) by the positive lower bound on $a$.

This is an obstruction to the previous proof hypothesis, not a
counterexample to uniqueness. The single-threshold condition
does not imply convergence of the conditional tests by this
argument. It can still restrict initial dispersion. The bounded
elliptic setting and additional assumptions remain; no Lean
certification is claimed.
