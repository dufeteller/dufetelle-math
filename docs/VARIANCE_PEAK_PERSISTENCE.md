# A quantitative variance window without a second moment modulus

Keep the background hypotheses of
[first moment time rigidity](FIRST_MOMENT_TIME_RIGIDITY.md),
without its strengthened tail assumption. In particular use the
joint point start, full (H), bounded uniformly elliptic coefficients,
bounded drift, smooth autonomous bounded positive multiplier bounded
away from zero, the reference bound $\operatorname{Lip}_x n\le Ct^{-\kappa}$
with $0\le\kappa<1/2$, and the retained strip, score and trace inputs.
There is no sparse band test or variance regularity assumption.

Take any $0<\alpha<1$ for which the scalar tail bound
$Q_\tau(l)\le C\tau(1+l)^{-\alpha}q_\tau(l)$ holds away from the
center. Under (H) one can take every $\alpha<\alpha_*$
of [scalar suffix control](SCALAR_SUFFIX_CONTROL.md).
For every $a_*>0$ and
$$
 0<M<\frac{1-2\kappa}{5(1-\alpha)}
$$
we have
$$
 \fint_s^{2s}\operatorname*{ess\,sup}_{a_*\le |x-x_0|\le t^{-M}}
 v(t,x)\,dt\longrightarrow0,\qquad v=R[(V-n)^2]. \tag{1}
$$
In particular, if in the nonzero case the entropy logarithm
$y=1+\log(1/E)$ satisfies $y(t)\le Ct^{-P}$ with
$$
 P<1+\frac{2(1-2\kappa)}{5(1-\alpha)}, \tag{2}
$$
then equality of one-time laws and subsequently trajectory laws
follows by [polynomial localization](POLYNOMIAL_PRICE_WINDOWS.md),
choosing $2M+1>P$. A sufficient version of (2) is that the
coefficient $C_0$ in $-y'\le C+C_0(y+L)/t$ be strictly below
the same threshold. Indeed integrating with factor $t^{C_0}$
gives $y=O(t^{-C_0})$ for $C_0>0$ by summing the bounded dyadic
averages of $L$. One can always increase a zero coefficient slightly.

## 1. Persistence over one short interval

On either outward shell $[L,2L]$, $L\ge1$, put
$H=s/L$, $D=s/L^\alpha$ and $\theta=H^2/D^2$.
Use $L=1$ with adjusted constants on the compact part away from
zero. Here $L$ denotes radius, not the score error above.
Use the good dates of conditional translations and the convergence
in slab measure of local oscillations of $n$ in time from first
moment time rigidity, on an enlarged polynomial window. These
discarded dates are counted only once. Write $C$ for linear
excess, $g=Q/C$, $k=aq/(2C)$ and $N$ for the excess-weighted
mean of $V$ as in first moment time rigidity. On enlarged shells
throughout $[s,3s]$,
$$
 g\ge c/D,\qquad k\ge c/D^2 .
$$
Indeed integrate $-\partial_l\log Q=q/Q\ge c/D$ outwards to
bound $C\le C' D Q$. On $[t,t+H^2]$ for a good starting date
we also have $k\le C'/H^2$ by (5) there.

Fix $d>0$. A peak $v(t,x_l)\ge d$ implies
$$
 v(t+u,x_l)\ge c_d,\qquad H^2/2\le u\le H^2 . \tag{3}
$$
For details, on $|z|\le c_d' H$ at the starting date the variance
is at least $d/2$ for a sufficiently small fixed $c_d'>0$,
outside a vanishing slab fraction. This follows by the locally
uniform subsequential compactness of variance sections in
[variance layers](VARIANCE_LAYER_DIRECTION.md): otherwise take
violating displacements with scaled length tending to zero.
Equivalently the compact profile $Qv_*=b$ and the scalar ratio
bound give this lower bound on a sufficiently small interval.
The latter argument uses only the first conclusion of time rigidity.

The joint transition density from $(x_l+z,y)$ to $(x_l,y')$
is at least $c/H^2$ for $|y'-y|\le H$ in the stated time range.
The Gaussian constants are uniform on the rescaled interval since
$Hs^{-\kappa}$ is bounded. For any number $m$ in the multiplier
range, $(V(x_l,y')-m)^2$ is at least
$(V(x_l+z,y)-m)^2-O(H)$ there. Integrating first in $y'$,
then in the starting factor and price gives a lower bound
$c_d q_t(l)$ for the final unnormalized second deviation, by
the starting scalar ratio bound. Divide by the upper convolution
bound $q_{t+u}(l)\le C' q_t(l)$ from time rigidity and take $m$
equal to the final mean. This proves (3).

## 2. Price width from the change in mean

By (4) of time rigidity and the upper bound on $k$,
$$
 n(t+H^2,x_l)-n(t,x_l)
 \ge c_d\theta-O(s^{1-\kappa}).
$$
Indeed integrate $kv/n$ using (3) on the last half and
nonnegativity on the first half. On the specified polynomial
window $s^{1-\kappa}=o(\theta)$ uniformly since
$2M(1-\alpha)<1-\kappa$. Thus by spatial Lipschitz continuity
at both dates a positive change at least $c_d'\theta$ holds
on a price interval of length $c_d''s^\kappa\theta$ in the
enlarged shell. On that interval the same excess identity in
the opposite direction gives $\int_t^{t+H^2}kv\,d\tau\ge c_d'''\theta$.
Use the lower bound on $g$ to conclude
$$
 \int_t^{t+H^2}\int_{\rm enlarged} gkv\,dl\,d\tau
 \ge c_d s^\kappa\theta^2/D.
$$

## 3. Counting dates

Integrate over the good peak dates. Each time is counted for
at most $H^2$ starting dates. The whole-slab budget (3) of time
rigidity bounds the peak fraction by
$$
 C_d\frac{H^2D}{s^{1+2\kappa}\theta^2}\frac{L^3}{s}
 = C_d s^{1-2\kappa}L^{5(1-\alpha)} .
$$
The sum over dyadic shells up to $O(s^{-M})$ tends to zero.
Bounded variance and arbitrary $d$ prove (1).

This is a finite window, with a threshold on the growth exponent
for the uniqueness application. No estimate placing the general
model below that threshold is claimed. This proof has not been
verified in Lean.

[Integrating the second excess](SECOND_EXCESS_BUDGET.md) improves both thresholds by replacing 5 with 4.
