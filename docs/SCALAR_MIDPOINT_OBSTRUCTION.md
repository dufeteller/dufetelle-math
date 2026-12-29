# A scalar midpoint obstruction and a conditional transition layer

## Result

The positive-part test (1) of [midpoint affinity](SCALAR_MIDPOINT_AFFINITY.md)
does not follow from (H), even in measure on shrinking time slabs.
The same example can have constant multiplier mean and constant
strict correlation while failing uniform ordinary conditional
Wasserstein Lipschitz continuity and the translation conclusion
of [conditional translations](CONDITIONAL_TRANSLATIONS.md) without
its transport assumption.

This is a counterexample to auxiliary regularity assertions only.
The example has a unique strong solution and does not disprove
nonlinear uniqueness.

## 1. One fixed measurable target

Start at $(0,0)$. Take $s_1=1/16$, $s_{n+1}=s_n^3$ and put
$$
 F(y)=\int_0^y [3/2-\tfrac14\tanh(20(v-1))]\,dv,\qquad
 \sigma(y)=1/F'(y).
$$
Take the scalar log-price variance $a(t,x)=\sigma(x)^2$ on
$(3s_{n+1},s_n]$ and one at all other dates. Thus
$16/49\le a\le1$, with a uniform spatial Lipschitz constant
and measurable time dependence. Let
$$
 dX=-a(t,X)dt/2+\sqrt{a(t,X)}\,dW,\qquad
 Y=\rho W+\sqrt{1-\rho^2}\,B
$$
for independent Brownian motions and fixed $0<\rho<1$.
This is calibrated with $V=1$ and $m=1$. The joint covariance
is uniformly elliptic. The spatial Lipschitz coefficients give
strong existence and pathwise uniqueness. The variable $y$ in
$F$ below is an intermediate log price, not the factor.

Fix $s=s_n$, $e=3s^3$, $t=(1+\theta)s$, $1\le\theta\le2$.
The target is one throughout the last interval $(s,t]$.
For terminal price $x$ the posterior of $Z=X_s$ is proportional to
$$
 q(s,y)\exp\left(-\frac{(x-y+\theta s/2)^2}{2\theta s}\right)dy .
 \tag{1}
$$

## 2. A forbidden interval for the intermediate price

Uniformly on compact $y$ sets,
$$
 s\log q(s,y)\longrightarrow -F(y)^2/2 .
$$
Indeed on $[e,s]$ the coordinate $F(X)$ has unit volatility and
bounded smooth drift $-(\sigma+\sigma')/2$ evaluated at
$F^{-1}$, with bounded derivative. The transition density from
$w$ to $y$ is the Gaussian of duration $s-e$ at $F(y)-F(w)$
times $F'(y)$ and a factor bounded above and below by
$\exp(\pm C(|F(y)-F(w)|+s))$ by the primitive drift formula
in midpoint affinity. Restrict $|X_e|\le\sqrt s$. Its complement
has probability at most $C\exp(-c/s^2)$ by bounded characteristics,
and its density contribution is bounded by that probability times
$C/\sqrt s$ by the uniform kernel upper bound. This proves the
claim on both sides.

Consequently on $0\le x\le10$ the posterior cost, up to its minimum,
is
$$
 I_{\theta,x}(y)=F(y)^2/2+(x-y)^2/(2\theta).
$$
All minimizers lie in a fixed compact set by coercivity. At $y=1$,
$$
 I''_{\theta,x}(1)=9/4-5F(1)+1/\theta\le -3
$$
since $F(1)\ge5/4$. Thus on a fixed neighborhood of one the
cost is strictly concave uniformly. Choose $b>0$ small enough
that $[1-2b,1+2b]$ lies strictly inside this neighborhood.
There is a uniform positive cost gap on this closed interval by
compactness of the parameter set and continuity of the minimum.
The posterior mass there is $O(e^{-c/s})$ uniformly. To justify
the Laplace bound, integrate on a fixed small interval around
any minimizer for the denominator using uniform continuity, and
use the compact log-density estimate for the numerator. The same
argument applies to other closed sets with a uniform gap, truncating
the tails first by the Gaussian upper bound. It also gives uniform
posterior exponential moments of every fixed linear weight for
small $s$, since the denominator costs at most $e^{C/s}$.

At $x=0$ the unique minimizer is zero. At $x=10$ the derivative
is strictly negative for all $y\le1$, because $FF'\le49/16$
there and $(y-10)/\theta\le-9/2$. Thus at the two ends the
posterior probability of $Z<1$ tends respectively to one and zero
uniformly in $\theta$. Continuity in $x$ in (1) gives a price
$x_s=x_s(\theta)\in[0,10]$ at which that probability is exactly
one half. Hence the posterior there puts at least $1/2-o(1)$
on each of $Z\le1-2b$ and $Z\ge1+2b$.

## 3. Failure of the price midpoint test

At this price write $E_*$ for posterior expectation. Completing
the square in the terminal Gaussian gives the exact identity
$$
 \frac{q(t,x_s+s)q(t,x_s-s)}{q(t,x_s)^2}
 =e^{-s/\theta} E_*e^{Z/\theta}\, E_*e^{-Z/\theta}.
$$
For independent posterior draws $Z,Z'$ the product equals
$E_*\cosh((Z-Z')/\theta)$. Opposite sides have probability
at least $1/2-o(1)$, with separation at least $4b$. Thus the
log ratio is bounded below by a fixed positive number for all
small $s$, uniformly for $1\le\theta\le2$. The shift $s$ is at
most $6t/(1+|x_s|)$. The price density is continuous so the same
failure holds for an essential supremum with slightly larger
shift allowance. The interval $[2s,3s]$ occupies half of
$[2s,4s]$. In particular throwing out a vanishing slab fraction
of dates cannot restore the midpoint test.

## 4. The conditional factor really changes on this scale

At terminal price $x_s+s$ the posterior of $Z$ is exactly the
previous posterior tilted by $e^{Z/\theta}$. If $p_+$ is its
probability of $Z>1$, then $p_+\ge1/2+c_0$ uniformly for small
$s$. Indeed on the upper side the conditional mean of the tilt
is at least $(1-o(1))e^{(1+2b)/\theta}$, and on the lower side
it is at most $e^{1/\theta}$. Both sides initially have mass
one half.

Put $G(y)=F(y)-y$, so $G'\ge1/4$. On the interval with
volatility $\sigma$, Itô's formula gives
$W_s-W_e=F(Z)-F(X_e)+O(s)$ with deterministic uniform error.
On the final interval $W_t-W_s=x-Z+\theta s/2$. Thus
$$
 Y_t=\rho(x+G(Z))+o_{\Pr}(1)
$$
under conditioning on either of the two prices, uniformly in
$\theta$. In detail, the probability of
$|W_e|+|X_e|>\sqrt s$ before conditioning is $O(e^{-c/s^2})$.
The final Gaussian kernel is bounded by $C/\sqrt s$ and the
denominator $q(t,x)$ is bounded below by $e^{-C/s}$ on the
compact price range. Hence the exceptional probability still
vanishes after conditioning. The independent $B_t$ keeps its
original law. The forbidden interval estimate applies also at
$x_s+s$ by the tilt and bounded tilt on that interval.

Take a price-dependent test, the same for the two laws being
compared at these two prices, rising linearly from zero to one
between $\rho(x_s+G(1))-\rho b/4$ and
$\rho(x_s+G(1))+\rho b/4$, constant outside. Its Lipschitz
constant is fixed. The separation of $G$ on the two posterior
regions implies its two conditional expectations are $1/2+o(1)$
and $p_++o(1)$. Thus both total variation and first Wasserstein
distance stay bounded away from zero at price distance $s$.
The conditional laws here can be taken continuous in price by
the final independent Gaussian increments and formula (1).

In particular even the averaged conditional gradient estimate on
all small cells cannot be automatic: integrating the absolute
price derivative of the conditional density over $[x_s,x_s+s]$
and the factor line bounds this fixed test difference from above.
That interval meets at most two dyadic cells of length between
$s$ and $2s$ up to endpoints, with length comparable to the test
scale on this compact range. At least one cell therefore has a
nonvanishing derivative integral.

The example pinpoints a limitation of comparing the entire factor
section when the multiplier does not distinguish the two branches.
The calibrated means in the example agree identically. The argument
is analytical and has not been verified in Lean.

[Two-moment localization](TWO_MOMENT_LOCALIZATION.md) uses scalar midpoint control only on high-variance sections.
