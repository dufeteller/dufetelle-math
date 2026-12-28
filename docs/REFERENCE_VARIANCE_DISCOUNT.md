# A reference variance discount for joint score tails

Keep the bounded elliptic setting, matched levels, mixed trace,
scaled density power and positive-strip hypotheses of
[dispersion weighting](DISPERSION_WEIGHTED_TAIL.md).
Replace both the mean regularity and pair score tests as follows.
Let $R$ be the reference conditional probability at $(t,x)$,
$r$ its joint density, $n=R(V)$ and $D>0$ a uniform bound
on the oscillation of $V$ in the factor. Set
$$
 Z=(V-n)^2/D^2,\quad v=R(Z),\quad S=t|\nabla\log r|^2,\qquad
 J=1+\eta^{-1}\log R(e^{\eta S}),\quad
 L=1+\log(1/v),\quad B=J/L .
$$
Take any fixed $\eta>0$ with $J$ finite almost everywhere.
Use $L=\infty$, $B=0$ at zero variance.
A sufficient condition for equality of the one-time and trajectory
laws is
$$
 M=\operatorname{ess\,sup}_{0<t<t_*}
       \int q(t,x) J(t,x)e^{\lambda B(t,x)}\,dx<\infty
 \tag{1}
$$
for one sufficiently large structural $\lambda$. Its threshold
may depend on $\eta$ but not on $M$. This involves only the
reference law. The other assumptions on the competitor remain.

## Two bounds on one production term

Write $P$ for the competing section, $N=P+R$,
$F=\mathrm{KL}(P\Vert R)$ and $H$ for Hellinger distance
without the half. The entropy inequality applied to $LZ$ gives
$$
 PZ\le (F+\log(1+e))/L
$$
since $R(e^{LZ})\le1+v(e^L-1)\le1+e$ by convexity.
At zero variance use $P\ll R$. Hence
$NZ\le C\min(1,(1+F)/L)$.

Next $R(e^{\eta(S-J)_+})\le 1+e^{-\eta}$.
Consequently $N[(S-J)_+]\le C_\eta(1+F)$.
Splitting at $J$ before multiplying by $Z$ gives
$$
 N[ZS]+N[Z]N[S]\le C_\eta(1+F)+3J\,NZ .
$$
For $W$ in dispersion weighting this proves, for $t\le1$,
$$
 H^2 W\le C\{F+\min(FB,H^2J)\}. \tag{2}
$$
Indeed $H^2\le\min(F,2)$ implies $H^2(1+F)\le3F$.
This step keeps the bound independent of large competitor
entropies on exceptional price sets.

## Mean regularity and forward bound

Using the reference alone gives $R[ZS]\le Jv+C_\eta$.
Since $vL\le1$ and
$n_x=R(V_x)+R[(V-n)\partial_x\log r]$, it follows that
$t|n_x|^2\le C(1+B)$. As $J\ge1$, (1) gives a positive
exponential moment of this squared scaled derivative. Thus (2)
of [local reference regularity](LOCAL_REFERENCE.md) follows by
the scaled marginal lower bound and tail integration.
Sections 1 through 4 of [Gaussian tilting](LOCAL_GAUSSIAN_TILT.md)
now give $y=1+\log(1/E)\ge c t^{-1/13}$ near zero if entropy
is positive somewhere. Only this last constant and the onset
time may depend on the size of the moment in the rate comparison.

## Backward bound

The signed production inequality and (2) give
$$
 tE'\le C_0\left(E+\int q\min(FB,H^2J)\right).
$$
For any $b>0$, use the first bound on $B\le b$ and the second
on its complement. The integral is at most
$bE+2M e^{-\lambda b}$. Taking $b=y/\lambda$ yields
$$
 -ty'\le C_0(1+2M/e+y/\lambda).
$$
Divide by $y$ and integrate backwards. The additive cost is
integrable against $dt/(ty)$ by the forward bound. Thus
$\log y(t)\le O(1)+(C_0/\lambda)\log(1/t)$, impossible for
$\lambda>13C_0$. This gives equality at each date, then equality
on paths by the retained fixed-coefficient strip comparison and
continuity at zero.

## What the discount permits

Write $u=|x-x_0|/\sqrt t$. If $J\le C(1+u^2)$ and $v$ tends
uniformly to zero as $u$ tends to infinity, then $B=o(u^2)$
uniformly in the wings. Gaussian price tails give (1) for every
fixed parameter. No rate of variance decay is required in this
example. Even $J\le C(1+u^{4-\delta})$ with $0<\delta<2$
works if $v\le C e^{-c u^2}$. These are sufficient envelopes,
not claims about the actual dynamics. The proof does not derive
(1) from (H), (L), (C), remove the matched-level restriction,
or handle degenerate and unbounded families. It is analytical
and has not been verified by Lean.

[Conditional factor tails](CONDITIONAL_FACTOR_CONE.md) give a primitive sufficient restriction on the multiplier under a polynomial score envelope.
