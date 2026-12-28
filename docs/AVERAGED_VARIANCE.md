# Arbitrary bounded contrast via logarithmic averages of reference variance

[Finite price moments](WING_MOMENTS.md) allow a moving price cutoff and a lower logarithmic average.

## Conditional theorem

Use [two growth estimates](TWO_GROWTH.md), **deleting the small
oscillation assumption**. In particular retain the positive-strip
regularity of the two laws, bounded uniformly elliptic real-factor
setting, finite initial support with initial levels agreeing up to
$O(\sqrt t)$, and the dyadic second moment bound for the logarithmic
reference score integral. Let $R=r/q$ be the reference conditional
factor law, $n=R(V)$ and $v(t,x)=R((V-n)^2)$. Instead suppose that
for every fixed radius $a>0$, for some fixed $t_0>0$,
$$
 \lim_{s\downarrow0}\frac{1}{\log(t_0/s)}
 \int_s^{t_0}\operatorname*{ess\,sup}_{|x-x_0|\ge a}
 v(t,x)\,\frac{dt}{t}=0 .
$$
Then the original trajectory laws agree. No rate of convergence,
conditional exponential concentration, or small contrast is needed.
The condition allows intermittent failures of concentration. It
still controls arbitrarily remote prices and is **not** derived here
from (H), (L), (C). For an autonomous bounded positive Lipschitz
multiplier and a deterministic factor start it suffices to check this
variance condition and the remaining regularity and score assumptions.

## The central contribution

Write $\mathcal V(t)=\operatorname*{ess\,sup}_x v(t,x)$.
The conditional tail estimate **before** imposing any cone condition
in [conditional tails](CONDITIONAL_TAIL.md) and Jensen give
$$
 R(\min_i |Y-y_i|^2)\le C(t(1+h(t))+|x-x_0|^2).
$$
Here $h$ is the logarithmic score integral. Subtract the deterministic
level $V(t,x_0,y_1)$ in the variance, use the nearest initial site,
spatial Lipschitz continuity and matching initial levels. Hence
$v(t,x)\le C(t(1+h(t))+|x-x_0|^2)$ near time zero.
The integral of $1+h$ in ordinary time is finite by dyadic summation.
The limsup of the logarithmic average of $\mathcal V$ is therefore
at most $Ca^2$ for every $a>0$. It is zero.

## Entropy transfer at a fixed tilt

Let $P=p/q$ be the competitor, $F$ its conditional entropy relative
to $R$ and $H$ the conditional Hellinger distance. Fix a positive
bound $D$ for the global oscillation and set $Z=(V-n)^2/D^2\in[0,1]$.
For any **fixed** $u\ge1$ Jensen and the exponential chord bound give
$$
 u P(Z)\le F+\log R(e^{uZ})
 \le F+(e^u-1)\mathcal V/D^2 .
$$
Also $R(Z)\le\mathcal V/D^2$. For $m=P(V)$, centering and
boundedness give, with constants independent of $u$,
$$
 \int(P+R)(V-m)^2dy\le C(F/u+e^u\mathcal V),\qquad
 \int(P+R)(V-m)^4dy\le C(F/u+e^u\mathcal V).
$$
Use $J,L$ of two growth estimates, so the fourth moment of the
scaled reference score under $P+R$ is at most $CJ^2$. Write
$K$ for the score expression in [ordinary entropy](ORTHOGONAL_PRICE.md).
Cauchy-Schwarz for its product term and the uniform boundedness
of the second moment of $V-m$ give
$$
 K^2\le C\left[1+\frac Jt
 \left(\sqrt{F/u}+e^{u/2}\sqrt{\mathcal V}\right)\right].
$$
The key is to multiply this by $H^2$ **before** estimating large
conditional entropies. Indeed $H^2\le\min(F,2)$ implies
$H^2\sqrt F\le\sqrt2 F$. The signed production inequality yields
$$
 E'\le CE+\frac Ct (u^{-1/2}+e^{u/2}\sqrt{\mathcal V})
          \int q FJ\,dx .
$$
No smallness or boundedness of the competitor's conditional entropy
was assumed.

## A variable coefficient in the backward estimate

Put $N=\int q e^{\eta F}$ with $\eta$ as in
[score lower bound](SCORE_LOWER.md). For small $\epsilon>0$,
Cauchy-Schwarz gives $\int q F e^{\epsilon J}\le C\sqrt{N e^L}$.
Jensen under $qF/E$ bounds $\int q FJ$ by
$CE(y+B)$ where $y=1+\log(1/E)$ for $0<E<1$ and
$B=1+L+\log(1+N)$. The slab averages of $B$ are bounded by the
earlier estimates. We have
$$
 -y'\le C+\frac{k(t)}t(y+B),\qquad
 k(t)=C_*(u^{-1/2}+e^{u/2}\sqrt{\mathcal V(t)}) .
$$
All constants in $C_*$ are independent of $u$. First fix $u$
large enough that $C_*/\sqrt u<1/2$. Then $k$ is bounded and
its upper logarithmic average is below $1/2$ by Cauchy-Schwarz
and the central contribution above. Only now let time tend to zero.

As in two growth estimates, positive-strip uniqueness and the
good-time trace reduce a nonzero solution difference to $0<E<1$
on a small interval $(0,b]$. The unchanged quadratic estimate
$-y'\le C(y^2+L^2)$ implies $y(t)\ge c/t$ there.
But integration backwards gives
$$
 y(t)\le\exp\left(\int_t^b k(s)\frac{ds}s\right)
 \left(y(b)+Cb+\|k\|_\infty\int_t^b B(s)\frac{ds}s\right).
$$
The final integral is $O(1+\log(b/t))$ by dyadic summation.
The exponential is bounded by $(b/t)^{3/4}$ for sufficiently
small $t$ by the logarithmic average bound (changing the fixed
upper endpoint has no effect). Thus $t y(t)\to0$, a contradiction.
The original marginal laws agree at every date, and positive-strip
fixed-coefficient uniqueness followed by continuity gives equality
of path laws.

The argument proves a conditional comparison. In particular it does
not verify the variance test for the six applications or handle the
unbounded and degenerate cases. The Lean additions cover scalar
inequalities, not the full comparison theorem.
