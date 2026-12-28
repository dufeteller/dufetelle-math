# Integrating the excess clock without a time modulus

[Linear excess](LINEAR_EXCESS.md) removes the fixed-threshold second moment modulus using an endpoint density estimate.

## A fixed threshold estimate

Use the model and regularity hypotheses of [the squared excess
clock](EXCESS_CLOCK.md) but **omit both additional moduli** for now.
Write $D=j/n-n\ge0$, with $n,j$ the first two reference conditional
moments. For a fixed sign and outward threshold $l\ge a_*>0$ denote
their values by $n(t,l),D(t,l)$ in outward coordinates. Define
$$
 \omega_{s,k}(l)=\sup_{\substack{s\le t\le2s\\0\le h\le kt}}
 (|n(t,l+h)-n(t,l)|+|D(t,l+h)-D(t,l)|).
$$
For each fixed $l$ with $\omega_{s,k}(l)\to0$ for every fixed $k>0$, one has
$\fint_s^{2s}D(t,l)dt\to0$. No continuity in time at the initial
endpoint is required. This alone is not uniform in the strike.

Indeed let $C=E[Z_+^2]$, $P=E[a\,1_{Z>0}]$, $Z=e(X_t-x_0)-l$
and $\tau'=P/C$ as in the previous proof. On positive strips
$C'=P+O(tP)$ and $\tau'\ge c/t^2$. Thus
$$
 \int_s^{2s}\tau'(t)dt\le2\log(C(2s)/C(s))
 \le C_0(1+l)^2/s .
$$
For the second inequality $C(2s)$ is bounded by the second
displacement moment. For the lower bound on $C(s)$ use the scalar
price martingale in outward coordinates. Its Brownian clock at time
$s$ lies in $[c s,C_1s]$. Require Brownian position at $cs$ to be
between $l+3$ and $l+4$, and subsequent increments up to $C_1s$
to stay above $-1$. The bounded drift costs at most one for small
$s$. Thus $C(s)\ge \exp(-C_2(1+l)^2/s)$ uniformly. This uses
only (H) on the target.

The first ratio $N=E_r[Z_+^2 V]/C$ satisfies
$$
 N'=\tau'\big(D(t,l)+e(t,l)\big).
$$
The error is bounded by $Ct$ plus the sum of the mean absolute
oscillations of $n$ and $D$ about their threshold values under
the normalized tail and squared excess measures. This follows
directly from the first numerator equation and $j/n=n+D$.
Call a uniform upper bound for these errors on the slab $\epsilon_s(l)$.
Nonnegativity of $D$, boundedness of $N$ and the two clock bounds
give
$$
 \fint_s^{2s} D(t,l)dt\le C s+C(1+l)^2\epsilon_s(l). \tag{1}
$$
This avoids the second ratio and its time derivative.

For fixed $l$ and fixed $k$, use the modulus on the first $kt$ of
outward displacement. On the complement the geometric tail bounds
in the excess clock proof give a uniformly vanishing error as $k$ increases, since both fields
are bounded. Taking $s$ to zero first gives $\epsilon_s(l)\to0$.

## A spatial compactness criterion for path uniqueness

On each ray suppose the following for small times.

1. For each fixed $l$ and every fixed $k>0$ the two fields have
   vanishing oscillation from $l$ over $[l,l+kt]$ as $t\to0$.
2. The functions $D(t,\cdot)$ are equicontinuous in the bounded
   coordinate $u=1/(1+l)$, uniformly as $t\to0$.

Then the original trajectory laws agree. Indeed for any tolerance,
a finite net in the bounded coordinate with nodes at finite
thresholds approximates the supremum of $D$ to that tolerance,
uniformly at small times. The maximum over this finite net has
vanishing slab averages by (1), so the supremum does too.
Since the variance is $nD$, [averaged variance](AVERAGED_VARIANCE.md)
applies. This imposes compactness in space on the variance ratio,
not a bound on either time derivative. For example equicontinuity
of both conditional moments in the bounded coordinate suffices.

## A quantitative alternative allowing deterioration of the spatial modulus

Instead suppose for $1/2\le\alpha\le1$ and
$0\le\gamma<\alpha^2/(1+\alpha)$ both $n,D$ satisfy
$$
 |f(t,l')-f(t,l)|\le C_{a_*}t^{-\gamma}
 \left|(1+l')^{-1}-(1+l)^{-1}\right|^\alpha
$$
on either ray. This also gives path uniqueness without a time
modulus. In fact for $l'=l+h$ the coordinate difference is bounded
by $h/(1+l)^2$. Uniform moment bounds for $h/t$ under both
normalized tail measures follow by the geometric series of the
excess clock proof. Hence
$$
 \epsilon_s(l)\le C(s+s^{\alpha-\gamma}(1+l)^{-2\alpha}).
$$
Choose $\gamma/\alpha<\beta<\min(1/2,\alpha-\gamma)$ and
$K=\lceil s^{-\beta}\rceil$. Use the $K$ equally spaced positive
nodes $u_i=i/((1+a_*)K)$ in the bounded coordinate. The interpolation
cost for the supremum is at most $Cs^{-\gamma}K^{-\alpha}$.
By (1), summing the slab averages at all nodes costs at most
$$
 C\left(sK^2+s^{\alpha-\gamma}K(1+\log K)\right).
$$
Here $\sum_i(K/i)^2\le C K^2$ and
$\sum_i(K/i)^{2-2\alpha}\le K(1+\log K)$ since $2-2\alpha\le1$.
All costs vanish, proving the same averaged variance criterion.
For $\alpha=1$ the allowed growth is $\gamma<1/2$.
For $\alpha<1$ no derivative bound on the conditional moments
is needed in this estimate. The original positive-strip assumptions
for entropy testing remain.

Neither compactness condition has been derived under (H), (L), (C).
Only the scalar estimates are represented in the accompanying Lean code.
