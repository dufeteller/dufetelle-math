# Backward persistence on the squared excess length

Keep the assumptions of [displaced thresholds](DISPLACED_THRESHOLD.md).
In particular these include the bounded uniformly elliptic joint point
setting with bounded drift, full (H), a smooth autonomous multiplier
bounded above and separated from zero with bounded spatial derivatives
through order two, the reference bound $\operatorname{Lip}_x n\le
Ct^{-\kappa}$ for $0\le\kappa<1/2$, and the retained global score,
strip and trace inputs. For any scalar tail exponent $\alpha<1$
as in [peak persistence](VARIANCE_PEAK_PERSISTENCE.md), the variance
conclusion now holds for
$$
 2M(1-\alpha)<1-2\kappa . \tag{1}
$$
In particular if the entropy logarithm in the nonzero case would
satisfy $y(t)\le C t^{-P}$ with
$$
 P<1+\frac{1-2\kappa}{1-\alpha},
$$
polynomial localization gives equality of the one-time laws, followed
by equality of the path laws using the separate strip comparison.
The new step uses the forward equation over an interval ending at
a displaced variance peak. It requires no backward diffusion kernel.

## 1. Initial transfer

Write $s\le t\le 2s$, $H=s/L$, $D=s/L^\alpha$ on an outward
shell of radius $L\ge1$. Use $L=1$ with adjusted constants on
compact rays separated from the initial price. At a good peak
$v(t,l)\ge d$ put $q_0=q_t(l)$ and $B^2=C(t,l)/q_0$, where
$C$ denotes linear excess. Recall $cH\le B\le C_1D$.
Sections 1 and 2 of displaced thresholds through (3) still apply:
the only exponent requirements for that transfer are
$s^{1-\kappa}=o(H^2/B^2)$ and $s^{-\kappa}B=o(H^2/B^2)$,
both consequences of (1). Bounded $B/H$ can be counted separately
as there. Thus for fixed small $b>0$ there is
$\tau_0\in[t,t+H^2]$ with
$$
 \int_{l+[2bB,3bB]} q_{\tau_0}(z)v(\tau_0,z)\,dz
 \ge c_d B q_0,\qquad C(\tau_0,l)\le C_2 B^2 q_0 .
$$
The second estimate is the scalar short interval bound at the
original peak. The good dates needed here were obtained on arbitrary
fixed polynomial windows before the variance estimate.

## 2. A cutoff tested against every constant center

Let $\chi$ be a smooth cutoff between zero and one supported inside
$I'=l+[bB,4bB]$, equal to one on the preceding inner interval,
with derivatives of orders one and two bounded by $C_j B^{-j}$.
Write $Z$ for outward displacement and evaluate the multiplier in
the original coordinates. For every constant $m$ in its bounded
range interval set
$$
 A_m(u)=E[\chi(Z_u)(V(X_u,Y_u)-m)^2].
$$
Then $A_m(\tau_0)\ge c_d Bq_0$ simultaneously for all $m$ by
conditional variance minimization. At every earlier time
$u\in[s/2,\tau_0]$,
$$
 \Pr(Z_u\in I')\le C(u,l)/(bB)\le C_3 B q_0 .
$$
Indeed $C_t\ge0$ on this ray at small times by the scalar tail
bound and the scalar excess identity. The generator applied to
the test defining $A_m$ is bounded absolutely by
$C_4 B^{-2}1_{I'}$ uniformly in $m$. Itô's formula therefore gives
$$
 |A_m(u)-A_m(\tau_0)|\le C_5 B q_0(\tau_0-u)/B^2 .
$$
Choose a fixed small $\epsilon_d>0$. On
$J=[\tau_0-\epsilon_d B^2,\tau_0]$ all these quantities $A_m(u)$
are at least $c_d Bq_0/2$. This interval is inside $[s/2,3s]$
since $B=O(s)$. At each date choose the constant $m=n(u,l)$
**after** applying the estimate. The contribution from the squared
difference of section means is at most
$C_6(s^{-\kappa}B)^2 Bq_0=o(Bq_0)$.
Consequently
$$
 \int_{I'}q_u(z)v(u,z)\,dz\ge c_d' B q_0,\qquad u\in J .
$$
This step controls the conditional variance even if the common
center varies rapidly in time.

## 3. From an averaged peak to a fixed change of mean

For $z\in I'$ and $u\in J$, $C(u,z)\le C(\tau_0,l)\le C_2 B^2q_0$.
With $k=aq/(2C)$ the preceding bound implies
$\int_{I'}kv\,dz\ge c_d''/B$. Hence at some $z_*\in I'$,
$$
 \int_J k(u,z_*)v(u,z_*)\,du\ge c_d''' >0 .
$$
Enlarge $J$ to a time interval whose endpoints depend only on $t$
and the dyadic length class. Specifically, for $R\le B/H<2R$
with $R\ge1$ use $J_R=[t-4\epsilon_d R^2 H^2,t+H^2]$.
Require its left endpoint to satisfy the scalar log increment
bound of [conditional translations](CONDITIONAL_TRANSLATIONS.md).
This costs a vanishing slab fraction even after all shifts:
the scalar score cutoff there discards $O(\sqrt s)$ of the enlarged
slab by Markov, translation by each fixed shift preserves measure,
and there are $O_M((1+|\log s|)^2)$ shell and length pairs.

At every threshold of the enlarged shell the scalar convolution
argument of section 3 of displaced thresholds, now started at
the left endpoint, yields
$$
 \int_{J_R} k\,du\le C_9(1+R^2).
$$
Indeed $|J_R|=O(R^2H^2)=O(s^2)$, the initial excess dominates
$H^2$ times initial density and the density grows by at most
$C\exp(C|J_R|/H^2)$ by the Gaussian upper convolution. Integrate
$C_t\le C_{10}q$ and use $C_t/C\ge k/2$.
The two excess mean errors of first moment time rigidity thus
cost at most $C_{11}s^{1-\kappa}(1+R^2)=o(1)$ uniformly by (1).
As $kv\ge0$, the change in $n$ over $J_R$ at $z_*$ is bounded
below by a positive constant depending on $d$. It remains at
least half as large on an interval of length $c_d s^\kappa$
by spatial Lipschitz continuity at the two endpoints. Applying
the same excess errors in reverse there gives
$$
 \int_{J_R}\int_{\rm enlarged}kv\,dz\,du\ge c_d' s^\kappa .
$$

## 4. Counting

The [second excess budget](SECOND_EXCESS_BUDGET.md) over
$[s/2,3s]$ follows by combining a fixed number of slabs. Each time
belongs to at most $O(R^2H^2)$ units of starting dates for a fixed
class. The good peak fraction in this class is therefore at most
$$
 C_d R^2 H^2 s^{-\kappa} L^2/s^{1+\kappa}
 = C_d s^{1-2\kappa}R^2 .
$$
Summing to $R\le C L^{1-\alpha}$ and then over dyadic shells
gives a vanishing fraction under (1). Boundedness of $v$ and
arbitrary $d>0$ give the claimed slab average. This still leaves
a finite window for fixed $\alpha<1$. No Lean verification is
claimed.

[Ordered profiles](ORDERED_BACKWARD_PEAK.md) permit measurable time dependence and Lipschitz factor tests.
