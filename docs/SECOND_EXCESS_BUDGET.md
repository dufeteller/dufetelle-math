# Integrating the second excess in time

Use the hypotheses and notation of
[variance peak persistence](VARIANCE_PEAK_PERSISTENCE.md).
The denominator **5 can be replaced by 4** in both window and
growth thresholds. In detail the variance conclusion holds for
$$
 4M(1-\alpha)<1-2\kappa .
$$
Consequently equality at each date, followed by path law equality
under the retained strip inputs, holds if the nonzero case would
satisfy $y(t)\le C t^{-P}$ for some
$$
 P<1+\frac{1-2\kappa}{2(1-\alpha)} .
$$
This remains a conditional result. The estimate below does not
use any variance modulus or enhanced target regularity.

## A budget with one fewer hazard factor

On an outward ray let $Z$ be the outward price displacement.
For fixed $l$ write $C=E[(Z-l)_+]$, $Q=\Pr(Z>l)$ and define
$$
 J=\tfrac12 E[(Z-l)_+^2]=\int_l^\infty C(t,z)\,dz,
 \qquad U=J/C .
$$
Use $g=Q/C$, $k=aq/(2C)$, $b=C_t/C$ and let $N$ be the
excess-weighted multiplier mean. All time derivatives below
hold almost everywhere on positive strips. The scalar tail
bound gives $U\le C_1D$ by integrating $g\ge c/D$ outwards,
where $D=s/L^\alpha$ on the enlarged shell at $s\le t\le3s$.
In particular $U$ is nonnegative. By the scalar forward equation
or Itô's formula for the squared excess,
$$
 |J_t|\le C_1(Q+C),\qquad U_t=J_t/C-bU .
$$
Indeed the drift term is bounded by the first excess times a
constant and the diffusion term by a constant times the tail.
Gaussian tails allow localization. The first derivative of the
payoff is continuous at the threshold. Since $|b-k|\le C_1g$
and $g/k=2Q/(aq)\le C_2 D$, we have $b\ge k/2$ for small $s$.
Thus **at each threshold**,
$$
 \int_s^{3s} kU\,dt\le 2U(s,l)+C_3\int_s^{3s}(1+g)\,dt. \tag{1}
$$
This uses the favorable sign of the terminal value.

The excess identity for the autonomous smooth multiplier gives
$$
 N_t=k(v/n+n-N)+O(1+g).
$$
Here $n$ and $v$ are the threshold conditional mean and variance.
The moment bound yields $|n-N|\le 2C_4s^{-\kappa}U$ by integrating
the spatial Lipschitz estimate against the excess weight.
Integrating the preceding identity, using the boundedness of
$N,n$, positivity of $n$ and (1), proves
$$
 \int_s^{3s} kv\,dt
 \le C_5\left[1+s^{-\kappa}\left(D+\int_s^{3s}(1+g)\,dt\right)\right].
$$
Now integrate over $[L/2,3L]$. The spatial integral of $g$
is a difference of logarithms of $C$, bounded by $C_6 L^2/s$
by the scalar Gaussian lower bound and bounded first moment.
As $L\ge1$, the resulting budget is
$$
 \int_s^{3s}\int_{L/2}^{3L}kv\,dl\,dt\le C_7s^{-\kappa}L^2. \tag{2}
$$
The same argument applies to a compact interval separated from
the initial point with $L=1$ and adjusted constants. Using the
previous $gkv$ budget and only $g\ge c/D$ would lose a factor
$L^{1-\alpha}$ here.

## Counting peak dates again

Let $H=s/L$, $\theta=H^2/D^2$. The new range still gives
$s^{1-\kappa}=o(\theta)$ uniformly. The good dates used for
short-time persistence are available on every fixed polynomial
window by first moment time rigidity, independently of any
variance conclusion. Thus sections 1 and 2 of variance peak
persistence apply through the step **before** multiplying by $g$.
A good peak date consumes at least $c_d s^\kappa\theta^2$
of the integral of $kv$ on the enlarged shell over $[t,t+H^2]$.
Integrating in starting dates and using (2) bounds the fraction by
$$
 C_d\frac{H^2s^{-\kappa}L^2}{s^{1+\kappa}\theta^2}
 = C_d s^{1-2\kappa}L^{4(1-\alpha)} .
$$
The dyadic sum vanishes in the stated range. The variance conclusion
and polynomial localization now follow exactly as in the linked
proof. This does not give arbitrary windows for fixed $\alpha<1$,
nor remove the auxiliary ellipticity, moment and score assumptions.
There has been no Lean verification.

[Displaced threshold persistence](DISPLACED_THRESHOLD.md) improves the denominator from 4 to 3.
