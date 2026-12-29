# Polynomial price windows and ordinary transport in the wings

## 1. Localization under the full target (H)

In [averaged variance](AVERAGED_VARIANCE.md) keep all hypotheses
except its variance condition. In particular retain the bounded
elliptic setting and the score, strip and trace inputs. It suffices
for every fixed $a_*>0$ and every finite $M>0$ to have
$$
 \fint_s^{2s}\operatorname*{ess\,sup}_{a_*\le |x-x_0|\le t^{-M}}
 v(t,x)\,dt\to0,\qquad v=\operatorname{Var}_{R(t,x)}V(t,x,\cdot).
 \tag{1}
$$
In fact one sufficiently large model-dependent $M$ suffices.

Suppose entropy is positive somewhere. With the notation and
positive-strip propagation of [two growth estimates](TWO_GROWTH.md)
one has $0<E<1$ near zero and $y=1+\log(1/E)\ge c/t$.
The unrestricted bounded-contrast estimate
$-y'\le C+C_0(y+L)/t$ also gives $y(t)\le C_1 t^{-P}$ for any
$P>C_0+1$ by backward integration, using the bounded dyadic
averages of $L$. Choose $2M+1>P$. In the signed production
estimate use the variance transfer of averaged variance only
inside $|x-x_0|\le t^{-M}$. On the complement use $H^2\le2$
and $K^2\le C(1+J/t)$. If $b$ denotes the complementary price
probability, Jensen gives
$$
 \int_{\rm outside}q J\le b(L+\log(1/b))
$$
by the exponential moment defining $L$ (enlarging it by a constant).
Since $b\le C\exp(-c/t^{2M+1})$, this part of production is at most
$C E(1+L)$ for all sufficiently small times. The inequality uses
the lower bound $E\ge\exp(1-C_1 t^{-P})$, not a lower bound
independent of time.

The central part $|x-x_0|<a_*$ is handled as in averaged variance
by sending $a_*$ to zero. Thus (1) gives zero logarithmic average
of the variance supremum inside the growing window. The backward
inequality of that note is unchanged except for an integrable
additive $C(1+L)$ in the bound on $-y'$. The same contradiction
with $y\ge c/t$ proves equality of the joint laws at every date,
then equality on path space by the retained fixed-coefficient
comparison. This step imposes no extra target restriction.

## 2. Obtaining (1) without compactification

Here are sufficient additional hypotheses. Use a joint point start,
bounded drift and the bounded elliptic regular setting above.
Assume $V(t,x,y)=\Phi(t,x,F(x,y))$ with $F$ bounded globally
Lipschitz and $\Phi$ nondecreasing and uniformly Lipschitz in its
last argument. Keep the uniform spatial Lipschitz bound on $V$.
Assume ordinary, uniform first Wasserstein Lipschitz continuity
$$
 W_1(R(t,x),R(t,x'))\le C|x-x'|
$$
of the reference **factor** sections at small times. No convergence
at either price infinity is required. In addition assume on each
outward ray $l=|x-x_0|\ge a_*>0$ the scalar bound
$$
 Q_t(l)\le C_{a_*}\frac{t}{1+l}\,q(t,x_0\pm l), \tag{2}
$$
where $Q$ is the outward price probability. The extra decay in
$l$ here is not supplied by the previously proved uniform bound
under (H). Section 3 gives a class where it holds.

Fix a slab $s\le t\le2s$ and threshold $l\ge a_*$. In outward
coordinates put $h=s/(1+l)$, $C(t)=E[(X^{\rm out}_t-l)_+]$,
$P(t)=a(t,x_l)q(t,x_l)/2$. Here $X^{\rm out}=\pm(X-x_0)$,
$x_l=x_0\pm l$. Mollify $F$ in both spatial variables at scale
$h$, obtaining $G$ with error $O(h)$, bounded gradient and
second derivatives $O(1/h)$. Hold this function fixed on the slab.
Set $N=E[(X^{\rm out}_t-l)_+G(X_t,Y_t)]/C(t)$ under the reference.
The excess identities of [linear excess](LINEAR_EXCESS.md) give
$$
 C'=P+O(Q),\qquad
 (CN)'=P\,R[GV]/R[V]+O(Q+C/h),
$$
with conditional expectations at $x_l$. Indeed only the second
price derivative of the positive part contributes a boundary mass.
All first derivative and mixed terms cost $O(Q+C/h)$ by the
coefficient bounds. The identities follow by smoothing the payoff
and passing on positive strips, at almost every threshold.

By (2), $Q(l+u)\le e^{-cu/h}Q(l)$ for $u\ge0$, so $C\le ChQ$
(where the multiplier on the right is a structural constant)
and $P/C(t)\ge c/h^2$. Moreover the excess-weighted mean distance
from the threshold is at most a constant times $h$: integrate
$Q(l+u+w)\le e^{-cw/h}Q(l+u)$ in both variables and use the
second moment tail formula. The ordinary transport hypothesis
and the Lipschitz bound on $G$ now give $|N-R[G](x_l)|\le C'h$.
Consequently
$$
 N'\ge (P/C(t))(c'v(t,x_l)-C'h).
$$
Indeed the pair covariance identity and monotone Lipschitz property
give $\operatorname{Cov}_R(F,V)\ge v/\operatorname{Lip}(\Phi)$
(use a positive upper bound for the Lipschitz constant). Replacing
$F$ by $G$ costs $O(h)$.

Finally $\int_s^{2s}P/C(t)\,dt\le C'(1+l)^2/s$ by
$(\log C)'=(P/C)(1+O(h))$ and the scalar Gaussian lower bound
on $C(s)$ obtained by integrating one unit beyond the threshold.
Boundedness of $N$ and the lower clock bound imply
$$
 \fint_s^{2s}v(t,x_l)\,dt
 \le C'\left(h^2/s+h\right)\le C''s/(1+l).
$$
Integrating up to $s^{-M}+1$ costs only $O_M(s(1+|\log s|))$.
The variance is uniformly Lipschitz in price by ordinary transport
and bounded Lipschitz $V$. A peak above any fixed positive height
therefore forces a fixed positive spatial integral on the slightly
enlarged interval (use lower threshold $a_*/2$). Markov's inequality
and boundedness give (1).

## 3. A target class with the stronger scalar bound

Allow the full (H) on a bounded price interval and assume only that
on each exterior ray the variance is independent of price, with
possibly different measurable time functions on the two rays.
On bounded ranges away from zero use [linear excess](LINEAR_EXCESS.md).
To justify the
Gaussian comparison despite possible returns to the interior, use
the following last-exit-free decomposition.

For the scalar diffusion let $b$ be a fixed exterior boundary on
the ray, and let $d=b+1$ in outward coordinates, with $b>0$.
Start an excursion at each hit of $d$ following a return to $b$
(the first starts at the first hit of $d$), stopping at the next
hit of $b$. Every terminal event beyond $l>d+1$ lies in exactly
one such excursion, by continuity and finitely many unit crossings
on each compact time interval. Conditional on the start time,
the killed transition from $d$ is Brownian motion with constant
drift $\mp1/2$ in variance clock $u=\int_{\rm start}^t a_{\rm ray}$,
killed at $b$. Its density at $w>d$ is the unrestricted drifted
Gaussian times $1-\exp(-2(d-b)(w-b)/u)$ by reflection of the
Brownian bridge. At $w=l$ this factor exceeds $1/2$ for small $t$.
Its tail is at most the free Gaussian tail, hence at most
$C t/(1+l)$ times its density at $l$, increasing the large-price
threshold if necessary. Sum the nonnegative measures over the
excursions by the strong Markov property. This proves (2) for
both rays without any time smoothness. No conditioning at a last
exit time is used.

The transport, entropy and strip assumptions remain additional.
In particular the argument does not prove (2) for arbitrary (H)
or uniqueness under (H), (L), (C). This is an analytical result
without Lean verification.

[Unit excess clock](UNIT_EXCESS_CLOCK.md) gives an alternative under full (H) using temporal control of the first conditional moment.
