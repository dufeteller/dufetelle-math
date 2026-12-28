# Local Gaussian tilting and a polynomial moment bound

## Conditional theorem

Keep the bounded elliptic joint setting, (H), positive-strip
regularity and comparison, matched finite initial labels, mixed
trace and scaled density power hypotheses of
[local reference regularity](LOCAL_REFERENCE.md).
Either of the following score tests suffices:

* For $Z=tK^2$ of that note, assume
  $\sup_{0<t<t_*}\int q\exp(\lambda Z)<\infty$ for every
  fixed $\lambda>0$, with essential suprema.
* Use the [reference-only form](REFERENCE_SCORE_FORM.md)
  with its sufficiently small Fisher allowance. Require the same
  family of exponential moment bounds for $B$ in place of $Z$.

In both cases one sufficiently large structural $\lambda$ suffices.
No uniformity in the size of the integral as $\lambda$ grows is
needed. The law comparison is unchanged. For example one may take
a price envelope $Z\le f(|x-x_0|/\sqrt t)$ with $f$ locally
bounded and $f(r)=o(r^2)$ at infinity, without a prescribed rate.
The Gaussian price tail then proves the test. The statement
concerns the **squared** score quantity $Z$. These are still
additional assumptions, not consequences of the primitive ones.

## 1. Where the old moment loss occurred

Use the scaled slab coordinates of local reference regularity.
The proof of its local coefficient bounds only needs one positive
exponential moment, since it only estimates the tail of the mean
derivative. In the reference-only version test the form with the
reference itself. Denote by $r_s$ the scaled reference density,
by $z$ a joint point and by $D=1+d(z)$ one plus distance to the
nearest scaled initial label. In the following equations $a_0$
is the **joint covariance matrix** in scaled coordinates and
$b_0$ the bounded drift. In the ball of radius $\rho=c_0/D$
the Gaussian estimates for killed and entering paths in that
note hold. We also have, for $0<h<1/2$ and points within this ball,
$$
 |a_0(v,y)-a_0(v,y')|\le C h(D+\sqrt{\log(4/h)})
 \quad (|y-y'|\le h).
$$
All constants here are for one fixed pair satisfying the test.
In particular $r_s(\theta,z)\ge c\exp(-C_0D^2)$ on $[1,2]$.
We replace the iterated cylinder comparison by
$$
 r_s(\theta',z')\asymp r_s(\theta,z),\qquad
 |z'-z|\le c D^{-5},\quad |\theta'-\theta|\le c^2D^{-10}.
 \tag{1}
$$
This polynomial radius, instead of an exponential of a squared
logarithm, is the main point.

## 2. A short transition at moderate displacement

Fix large constants $M$ and then $L>4M$, to be chosen. Put
$r=c_*D^{-4}$ with $c_*$ small enough that $LDr\le\rho/8$.
Extend the coefficients from this smaller ball around $z$ by
radial projection. With $\bar a(v)=a_0(v,z)$ the extended
covariance differs from $\bar a$ by at most $C_L D^{-2}$.
Indeed $LDr= Lc_* D^{-3}$ and the displayed modulus applies.
Constants in this estimate can be kept bounded as $c_*$
decreases. The extended coefficients at spatial scale $r$
have a uniform half-Hölder constant.

Use the same starting time $\theta-2r^2$ for transitions to
$(\theta',z')$ with $|z'-z|\le r/D$ and
$|\theta'-\theta|\le r^2/(2D^2)$. In units of $r$ in space
and $r^2$ in time let $T$ be the resulting duration, in
$[3/2,5/2]$. For starting point $y$ with $|y-z|\le MDr$,
write $d=(z'-y)/r$, and $\Sigma$ for the integral of the frozen
matrix in these time units up to $T$. The extended density from
$y$ to $z'$ in original slab coordinates is comparable to
$$
 r^{-2}\exp(-d^\top\Sigma^{-1}d/2). \tag{2}
$$

To see this take $\xi=\Sigma^{-1}d$, of size at most $C M D$,
and tilt the Brownian driver in the new units by the integrand
$\sigma^\top\xi$, $\sigma\sigma^\top=a_0$ using the extended
matrix. Under the tilted law subtract the deterministic path
$\int_0^v\bar a\,\xi$ in these units. The new drift is
$r b_0+(a_0-\bar a)\xi$, uniformly bounded, and the translated
covariance is still uniformly elliptic and spatially half-Hölder.
The target endpoint after translation is the starting position.
The uniform upper and lower Gaussian estimates from the frozen
parametrix, with chaining for fixed bounded durations, therefore
give density bounded above and below by positive constants there.
On paths ending at the required displacement the inverse
log likelihood is
$$
 -\xi^\top d+\int_0^T r\xi^\top b_0\,dv+
 \tfrac12\int_0^T \xi^\top a_0\xi\,dv
 =-\tfrac12 d^\top\Sigma^{-1}d+O_{M,L}(1).
$$
This follows from $r|\xi|+D^{-2}|\xi|^2=O_{M,L}(1)$.
One may apply the bounds to shrinking endpoint balls with the
tilt fixed at their center, and use continuity or differentiation
of densities. This proves (2). Relative to the center transition
the displacement changes by $O(1/D)$ and the matrix integral
by $O(1/D^2)$, so the two exponents differ by a bounded amount
even for time-measurable coefficients.

## 3. Removing the extension

We give the order of choices to avoid a dependence of an
exponential rate on the size of the extension ball. Start with
the original transition estimates on the radius-$\rho$ ball.
For starts outside $MDr$ they bound the density at the indicated
endpoints by
$C r^{-2}\exp(-cM^2D^2)$, using also the entry estimate for
starts beyond $\rho/2$. Here the constants are independent of
$M,L$. Choose $M$ large enough relative to $C_0$.
For starts within $MDr$, compare the extended kernel with that
killed at radius $LDr$. The contribution after exit is at most
$C r^{-2}\exp(-c L^2D^2)$ by the extended untilted upper
Gaussian bound. The constants can be chosen independently of
$L$ because the extension by projection preserves the original
modulus at scale $\rho$ and the duration is $O(r^2)$.
The original process after its first exit has the same upper
error by applying the original radius-$\rho$ estimate from
the exit point, including its entry remainder. These estimates
are uniform in the remaining shorter duration by the Gaussian
exponent. The killed parts agree by local uniqueness.
Choose $L$ large and then $c_*$ small. Both additive errors
are bounded by a small fraction of $r_s(\theta,z)$ for all
sufficiently large $D$, since polynomial prefactors are harmless.
For the lower comparison first integrate (2) over nearby starts
at both dates and use the bounded ratio of the two frozen
expressions. Choose $D$ sufficiently large also relative to
the fixed comparison constants. The discarded errors are then
smaller than half the resulting lower bound. On bounded $D$
the existing uniform lower and polynomial upper bounds suffice.
This proves (1).

## 4. Quantitative consequence

In the interior gradient proof of local reference regularity
one can now take radius $h=c p^{-2}(1+j)^{-5}$ on shell
$j\le d(z)<j+1$, for $p\ge4$. Reduce $c$ to fit (1).
The freezing error is still absorbable and the scaled divergence
drift is uniformly bounded in $L^p$ by the same calculation.
Dividing by the local lower bound and summing the covering gives
$$
 \|\nabla\log r_s\|_{L^p(\text{shell }j)}
 \le C p^3 (1+j)^{5+2/p}.
$$
As in [averaged scores](AVERAGED_SCORE.md), take $p=6m$,
use the scaled density $L^{3/2}$ bounds and extract half the
Gaussian shell mass by Cauchy-Schwarz. The resulting norm of
order $m\ge2$ under the sum of both laws is at most $C m^6$:
the factor $(1+j)^{5m+1/3}$ summed against $e^{-cj^2}$ costs
at most $(C\sqrt m)^{6m}$. The constants may depend on the
given exponential moment, but the power six does not.

Matched levels and displacement moments now give, for the
signed production coefficient $K_0$ of averaged scores,
$$
 \left(\frac1s\int_s^{2s}\int qK_0^{2m}\right)^{1/m}
 \le C m^{13}.
$$
Indeed the order-$4m$ norm of the scaled joint score costs
$C m^6$ and that of the centered scaled multiplier costs
$C\sqrt m$. The forward entropy argument of that note yields
$E(t)^{1/m}\le C t m^{13}$. Choosing the integer part of
$c t^{-1/13}$ with $c$ sufficiently small gives
$$
 y(t)=1+\log(1/E(t))\ge c' t^{-1/13}
$$
when entropy is positive. No optimality of the power is claimed.

## 5. Closing the backward estimate

In the backward argument use Jensen for the single exponential
moment with parameter $\lambda$. Under the subprobability
$qH^2/E$ completed at zero, the mean of $Z$ (or $B$ in the
reference-only test) is at most $(y+C_\lambda)/\lambda$.
In the form version first absorb the Fisher cost as in
[reference-only comparison](REFERENCE_SCORE_FORM.md).
Consequently
$$
 -y'\le \frac{C_*}{\lambda t}y+
 \frac{C'_\lambda}{t}+C_* b(t)(1+t^{1/4}y^{1/4}),
$$
where $C_*$ is independent of the moment size and $\lambda$.
It comes from the fixed bounded model and scalar form constants.
The entropy-transfer constant in the reference-only form costs
only an additive multiple of $1/t$. The scalar $b$ is integrable.
Fix $\lambda>13C_*$, use $y^{1/4}\le y$ near zero and integrate
backwards. One obtains
$y(t)\le C t^{-C_*/\lambda}(1+|\log t|)$, contradicting the
forward bound. Thus the original one-time densities coincide.
Positive-strip identification and continuity give path equality.

This proof does not derive the remaining exponential price
integral from the primitive assumptions. The weighted score
condition still restricts the far wings. The proof is analytical,
not a Lean certificate.

[A moving price tail criterion](MOVING_PRICE_TAIL.md) separates mean regularity from intermittent score growth.
