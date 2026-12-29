# Persistence at a displaced price threshold

Retain the hypotheses and notation of the
[second excess budget](SECOND_EXCESS_BUDGET.md). In particular
this is still the bounded elliptic joint point setting with full (H),
a smooth autonomous multiplier bounded above and below by positive
constants, $\operatorname{Lip}_x n\le Ct^{-\kappa}$ for
$0\le\kappa<1/2$, and the retained strip, trace and score inputs.
The variance conclusion holds whenever
$$
 3M(1-\alpha)<1-2\kappa . \tag{1}
$$
Thus the sufficient growth threshold for uniqueness becomes
$P<1+2(1-2\kappa)/(3(1-\alpha))$ by the same polynomial localization.
Here $\alpha$ is a scalar tail exponent as in
[peak persistence](VARIANCE_PEAK_PERSISTENCE.md).

## 1. The local length and a longer time interval

On the good starting dates of peak persistence let $v(t,l)\ge d$
in outward coordinates on a shell of radius $L$. Write $H=s/L$,
$D=s/L^\alpha$, $q_0=q_t(l)$ and
$$
 B=\sqrt{C(t,l)/q_0},\qquad cH\le B\le C_1D .
$$
Here $C$ denotes linear excess. The two bounds follow from the
local scalar ratio estimate on distances $H$ and the scalar tail
bound integrated outwards. Constants below are independent of
the shell, with the usual adjusted constants on compact rays
separated from zero.

At the starting date $q_t(l+z)\le C_2 q_0$ for **all** $z\ge0$.
Indeed compare the scalar transition from the initial price with
the transition started at the threshold using the ordered
transition ratio of [two moment localization](TWO_MOMENT_LOCALIZATION.md).
The latter kernel has global upper bound $C/\sqrt t$ and diagonal
lower bound $c/\sqrt t$. Splitting the tail at distance $B$ gives
$Q_t(l)\le C_3 B q_0$ since the farther mass is at most $C(t,l)/B$.
Choose a fixed small $b>0$. Throughout $0\le z\le 5bB$ we have
$C(t,l+z)\ge C(t,l)/2$ by integrating $-C_l=Q$.

For $bB\le z\le 4bB$ and $0\le u\le T_*=\epsilon BH$,
$$
 q_{t+u}(l+z)\le C_4 q_0,\qquad
 C(t,l)/4\le C(t+u,l+z)\le C_5 C(t,l). \tag{2}
$$
For the first bound convolve the scalar Gaussian upper kernel.
Starting points outward of $l$ use the preceding uniform bound.
At inward distance $r$ the initial ratio is at most
$C\exp(Cr/H+Cr^2/t)$ by conditional translations. The kernel
factor $\exp(-c(r+z)^2/u)$ absorbs both terms leaving a Gaussian
of half the exponent, since $u/t=o(1)$ and $z/u\ge b/(\epsilon H)$
for sufficiently small fixed $\epsilon$. For the second bound
use $0\le C_t\le C_6 q$ from the scalar excess identity and
$T_*\le C_7 B^2$. The same bounds hold at $z=0$ up to $H^2$
by the short interval scalar convolution estimate. In particular
$k\le C_8/B^2$ on the respective rectangles.

## 2. Transfer from the peak to an outward interval

Write $\theta=H^2/B^2$. Uniformly in the proposed window,
$s^{1-\kappa}=o(\theta)$ by (1). By short persistence at the
original peak, $q_{t+u}(l)v(t+u,l)\ge c_d q_0$ on the last half
of $[0,H^2]$. Thus $\int_t^{t+H^2}kv\,d\tau\ge c_d'\theta$.
As in peak persistence, use
$$
 |N-n|\le C s^{1-\kappa},\qquad
 |N_t-kv/n|\le C s^{1-\kappa} k
$$
to obtain a change in $n$ of at least $c_d''\theta$.
If $B/H$ is bounded by a fixed large constant the original
short-interval counting argument with this $\theta$ already
gives peak fraction $O_d(s^{1-2\kappa})$ per shell using the
second excess budget. Hence take $B/H$ so large that
$T_*\ge 4H^2$.

Since $s^{-\kappa}B=o(\theta)$, the change in $n$ persists
throughout $I=l+[2bB,3bB]$. By (2) and the same two identities,
$\int_t^{t+H^2}kv\,d\tau\ge c_d'''\theta$ at each such threshold.
Using $k\le C q/(B^2 q_0)$ there gives a date
$\tau_0\in[t,t+H^2]$ with
$$
 \int_I q_{\tau_0}(z)v(\tau_0,z)\,dz\ge c_d B q_0 . \tag{3}
$$
This is where spatial regularity of the first moment substitutes
for a width assumption on the second moment.

## 3. Propagation and counting

Let $I'=l+[bB,4bB]$. For every $\tau\in[t+T_*/2,t+T_*]$,
(3) holds with $I',\tau$ and a smaller constant. Indeed for
each starting price $z\in I$ integrate the joint Gaussian lower
bound over terminal prices within $c\sqrt{\tau-\tau_0}$ of $z$
and terminal factors within the same distance of the starting
factor. Take $c$ small so these prices lie in $I'$. For each
terminal price use its terminal mean as the center in the squared
deviation. Replacing the terminal multiplier by its starting value
costs at most $C\sqrt{T_*}$ in that square. Integration under the
starting conditional factor law bounds the resulting square below
by $v(\tau_0,z)$ for any such center. The error after integration
is $O(\sqrt{T_*} Bq_0)$ by (2). The joint Gaussian constants are
uniform as in peak persistence since $\sqrt{T_*}s^{-\kappa}=o(1)$.

By (2), integration in time and averaging over $I'$ now give
a threshold in $I'$ with
$$
 \int_t^{t+T_*}kv\,d\tau\ge c_d T_*/B^2=c_d\epsilon H/B .
$$
Here $\int k\le C T_*/B^2$, so the change in $n$ is at least
$c_d' H/B$. This change extends over length $c_d''s^\kappa H/B$
by spatial Lipschitz continuity. To transfer back to $kv$ on
this wider interval, (2) is no longer available. Instead use
the integrated error in the excess identity:
$$
 \int_t^{t+T_*} k\,d\tau \le C(1+T_*/H^2).
$$
Indeed at any starting threshold in the enlarged shell the
good-date scalar ratio bound convolved with the upper kernel
gives $q_{t+u}\le C q_t\exp(Cu/H^2)$ at that threshold,
by completing the square and using $T_*/t=o(1)$. Since initially
$C(t,\cdot)\ge c H^2 q_t$ there, integrate $C_t\le C_6 q$
and take logarithms using $C_t/C\ge k/2$. Consequently the error
is $O(s^{1-\kappa}B/H)=o(H/B)$ by (1). The space-time integral
of $kv$ on the enlarged shell over this interval is therefore
at least $c_d s^\kappa(H/B)^2$.

Group peaks by $B/H\in[R,2R]$ dyadically, enlarging the time
interval to $2\epsilon R H^2$ for counting. The budget (2) of
the second excess note bounds the fraction of these dates by
$$
 C_d R H^2 s^{-\kappa} L^2 R^2/s^{1+\kappa}
 = C_d s^{1-2\kappa} R^3 .
$$
One may count via the measurable set where the enlarged integral
exceeds the stated lower bound. Summing to $R\le C L^{1-\alpha}$
and then over dyadic shells proves (1)'s variance conclusion.
This still leaves a finite exponent restriction for $\alpha<1$.
No Lean verification is claimed.

[Backward persistence](BACKWARD_PEAK.md) extends the time interval to the squared excess length.
