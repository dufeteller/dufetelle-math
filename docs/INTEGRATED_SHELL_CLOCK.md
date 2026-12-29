# An integrated clock bound under the full scalar target

## Conditional uniqueness result

In section 2 of [polynomial windows](POLYNOMIAL_PRICE_WINDOWS.md)
**remove** the strengthened scalar hazard hypothesis (2).
Keep the bounded elliptic joint point setting, the full target (H),
the strip, score and trace hypotheses there, and the representation
$V=\Phi(t,x,F(x,y))$ with bounded Lipschitz $F$ and nondecreasing
uniformly Lipschitz last argument of $\Phi$. Replace ordinary
Wasserstein Lipschitz continuity by the following two spatial tests
on the reference sections, uniformly near time zero.

* The function $R(t,x)[F(x,\cdot)]$ is uniformly Lipschitz in price.
* On either outward ray, for each $d>0$, any variance peak
  $\operatorname{ess\,sup}_{L\le l\le2L}v(t,x_l)>2d$ with $L\ge1$
  has an interval in $[L/2,3L]$ of length at least
  $c_d L/(1+\log L)^p$ on which $v>d$ almost everywhere.
  Here $p\ge0$ is fixed, $x_l=x_0\pm l$ and
  $v=\operatorname{Var}_{R(t,x_l)}V(t,x_l,\cdot)$.
  On compact ray intervals away from zero require uniform spatial
  equicontinuity of the variance.

Then the one-time joint laws agree and the trajectory laws agree.
There is no temporal modulus on either conditional moment and no
convergence condition at spatial infinity. The second spatial test
is extra. For example a uniform Lipschitz bound in the coordinate
$\log(1+l)$ for the multiplier laws in first Wasserstein distance
implies it with $p=0$, since the multiplier is bounded.
Such continuity permits oscillations indefinitely far along the ray.

## 1. Conditional tail contraction by first passage

Let $Q_t(l)$ be the outward tail of the scalar price law and
$C_t(l)=\int_l^\infty Q_t(w)\,dw$ its linear excess. Uniformly
for $l,h\ge0$ at small times,
$$
 Q_t(l+h)\le C e^{-c h^2/t}Q_t(l),\qquad
 C_t(l+h)\le C e^{-c h^2/t}C_t(l). \tag{1}
$$
Indeed use the scalar diffusion with these marginals and stop on
first hitting $l$. From the hit, the probability of ending at
or above the hit level is bounded below by a uniform constant
by the Gaussian lower kernel over the remaining duration.
The probability of ending at least $h$ further is bounded above
by $C\exp(-c h^2/t)$ by the Gaussian upper kernel. The zero-duration
case follows directly. Apply the strong Markov property and then
integrate the first inequality from $l$ to infinity for the second.
This argument uses the scalar diffusion only.

## 2. Lower clock mass on an interval

Fix $t$ and set $g=Q_t/C_t$ and
$k(t,l)=a(t,x_l)q(t,x_l)/(2C_t(l))$. On an interval $I$ of
length $w$ with $w^2/t$ sufficiently large,
$$
 \int_I k(t,l)\,dl\ge c w^3/t^2. \tag{2}
$$
Indeed $g=-(\log C_t)'$ and $q/C_t=g^2-g'$ in the ray variable.
On the middle half $I'$ of $I$, (1) gives
$\int_{I'} g\ge c w^2/t-\log C$ after changing constants.
Take a smooth cutoff $\chi$ supported in $I$, equal to one on
$I'$, with $\int|\chi'|^2\le C/w$. Integration by parts gives
$$
 \int_I q/C_t\ge\int_I\chi^2(g^2-g')
 \ge\tfrac12\int_{I'}g^2-C/w .
$$
Cauchy-Schwarz on $I'$ and ellipticity prove (2).
This gives a spatial integral, not a pointwise hazard estimate.

## 3. Upper budget on a shell

Fix $s\le t\le2s$ and $l\ge a_*>0$. Repeat the frozen spatial
test of section 2 of polynomial windows, now mollifying $F$ at
scale $s$ independently of $l$. Denote the mollification by $G$
and the excess-weighted reference mean of $G$ by $N$.
The weaker [linear excess](LINEAR_EXCESS.md) estimate
$Q_t(l)\le C_{a_*}t q(t,x_l)$ suffices. It gives
$Q_t(l)/P(t,l)=O(s)$ and $C_t(l)/P(t,l)=O(s^2)$
for $P=a q/2$, and the normalized excess mean displacement is
$O(s)$ by the integrated geometric tail. Hence
$N-R(t,x_l)[G(x_l,\cdot)]=O(s)$ by the first spatial test and
uniform mollification error. The product identity gives
$$
 N'\ge k(c v-C s),\qquad
 (\log C_t(l))'=k(1+O(s)),
$$
where primes here denote time derivatives. The covariance bound
uses the monotone Lipschitz representation as in polynomial windows.
The scalar Gaussian lower bound at time $s$ gives
$\int_s^{2s} k(t,l)\,dt\le C(1+l)^2/s$.
Since $N$ is bounded we obtain
$$
 \int_s^{2s} k(t,l)v(t,x_l)\,dt\le C(1+l)^2.
$$
After integration on $[L/2,3L]$ the budget is at most $CL^3$,
with a uniform constant for $L\ge1$.

## 4. Summing over escaping peaks

If the level $2d$ is exceeded on the shell at time $t$, (2) and
the spatial test imply
$$
 \int_{L/2}^{3L} k(t,l)v(t,x_l)\,dl
 \ge c_d L^3/[s^2(1+\log L)^{3p}].
$$
The condition on $w^2/t$ holds uniformly for small $s$ because
$L/(1+\log L)^p$ has positive infimum on $[1,\infty)$.
The fraction of the slab occupied by this event is at most
$C_d s(1+\log L)^{3p}$. Summing over dyadic shells up to
$s^{-M}$ costs $O_{d,M}(s(1+|\log s|)^{3p+1})$, tending to zero.
On $[a_*,1]$ use the same argument on a fixed enlarged compact
away from zero with the fixed peak width given by equicontinuity.
Boundedness and then $d\downarrow0$ give (1) of polynomial windows.
Its entropy argument proves the stated comparison including the
separate fixed-coefficient step on positive strips.

The spatial peak test is stronger than ordinary equicontinuity
at large prices. This result removes the special target and temporal
assumptions of two alternative criteria, without deriving all its
own hypotheses from (H), (L), (C). The argument is analytical
and has not been verified in Lean.

[Excess level flux](EXCESS_LEVEL_FLUX.md) weakens the required width using a cancellation in the two derivatives.
