# A local mean test and the five-ninths threshold

Assume the autonomous bounded elliptic setting of
[short flux chords](SHORT_FLUX_CHORD.md) with the same entropy,
score, regularity, trace and strip inputs. The scalar tail requirement
in that proof can be relaxed to an available exponent
$\alpha\ge5/9$. One may reduce the exponent to $5/9$ throughout.
No additional growth threshold for the entropy logarithm is used.

## 1. A mean estimate inside the excess length

Write $H=s/L$, $D=s/L^\alpha$, $R=(H^2s^\kappa)^{1/3}$
on the outward shell and $t'=t+H^2$. Here $R$ is a length.
At a good peak of height $d$ put $q_0=q_t(l)$,
$B^2=C(t,l)/q_0$ as in short flux chords.
Choose $r=c\min(B,R)$ for a sufficiently small fixed $c$.
For $t\le u\le t'$ and $0\le z\le r$ we have
$$
 c_1(B/D)^2q_0\le q_u(l+z)\le C_1 q_0 .
$$
Indeed the upper estimate is the short convolution bound there
(use the same proof on fixed multiples of $D$). At the starting
date $Q_t(l)\le C Bq_0$ by scalar ordering and splitting the tail
at $B$. Hence $C(t,l+z)\ge B^2q_0/2$ by taking $c$ small.
Excess increases in time and $C(u,l+z)\le C_2 D^2q_u(l+z)$ by
the scalar power tail bound. This proves the lower estimate.

Take a nonnegative smooth price test $\psi$ supported in
$l+(0,r)$ by rescaling a fixed bump of nonzero integral.
Test the joint equation by $\psi(V-n_0)$ with $n_0=n(t,l)$.
The initial integral in absolute value is at most
$C s^{-\kappa}r\int\psi q_t$. At time $u$ the integral differs
from $(n(u,l)-n_0)\int\psi q_u$ by at most
$C s^{-\kappa}r\int\psi q_u$. The generator costs at most
$C q_0/r$ per unit time after integration because all derivatives
through order two of the multiplier are bounded, the coefficients
are bounded and the support length is $r$. Dividing by the lower
mass bound gives uniformly for $u\in[t,t']$
$$
 |n(u,l)-n_0|\le C_3(D/B)^2(s^{-\kappa}r+H^2/r^2)
 \le C_4(D/B)^2 H^2/r^2 . \tag{1}
$$
Here $B\le C D$ and $r^3\le H^2s^\kappa$.

## 2. A width adapted to each length class

It suffices first to consider shells tending to infinity in a
fixed polynomial window. Write $e=s^{-\kappa}D$ and
$W_0=c_d\min(D,H/\sqrt e)$ as in short flux chords.
Thus $W_0/H\to\infty$. Group peaks by $b\le B<2b$ dyadically
from $cH$ to $C D$. For this class use
$$
 W_b=\max(W_0,\ c_d' \min(b,R)b/D).
$$
For every fixed threshold in $l+[W_b/8,W_b/4]$ we claim
$$
 \int_t^{t'} kv\,du\ge c_d''H^2/b^2. \tag{2}
$$
For $W_b=W_0$ this is the pointwise estimate in sections 1–2 of
short flux chords before bounding $B$ by $C D$. In its mean transfer
case the change of $n$ and hence the transferred clock integral
are bounded below by a constant times $H^2/B^2$.

Otherwise choose $c_d'$ so small that $W_b\le r$. By (1) and
spatial Lipschitz continuity the deviation from $n_0$ on this
rectangle is at most $C_5(D/b)^2H^2/\min(b,R)^2=:E_b$.
In this branch $E_b\le C_5(c_d')^2 H^2/W_0^2=o(1)$.
The same integrated flux $Z$ as in section 2 of short flux chords
therefore satisfies
$$
 |Z''|\le C q_0 E_b,\qquad
 Z(z)=\int_t^{t'}\frac{aq}{2n}v(u,z)\,du+
 O((E_b+D)H^2 q_0).
$$
The first estimate follows by twice differentiating the excesses
at the endpoints. The second uses the product generator and
$Q+C\le C_6 Dq$. The error is negligible at both ends.
The chord defect is at most $C q_0 E_b W_b^2\le
C_7(c_d')^2 q_0 H^2$. Choose $c_d'$ small compared with the
short persistence lower bound at $l$. As in the linked proof this
yields (2) using $C(u,z)\le C_8 B^2q_0$.

## 3. Summing the path costs

For paths of variation $O(L)$ use a detection distance at most
$W_0/100$. On each class separately repeat the disjoint packing
and outward staircase shift of short flux chords at width $W_b$.
The price budget on that staircase is
$C_d s^{-\kappa}L(1+D/W_b)$, and (2) improves the fraction of
detected dates to
$$
 C_d s^{-1-\kappa}L b^2(1+D/W_b).
$$
One may use outer measure since the packing gives a finite cover.
The sum of $b^2$ is $O(D^2)$. The other sum satisfies
$$
 \sum_b b^2 D/W_b
 \le C_d D^2\sum_b b/\min(b,R)
 \le C_d D^2(1+\log(D/H)+D/R).
$$
Consequently the total fraction on good dates is at most
$$
 C_d\left[
 s^{1-\kappa}L^{1-2\alpha}(1+\log L)
 +s^{(4-4\kappa)/3}L^{5/3-3\alpha}
 \right].
$$
In the last term $D/R=
s^{(1-\kappa)/3} L^{2/3-\alpha}$. At $\alpha=5/9$ the first term
also vanishes uniformly since $L^{-1/9}(1+\log L)$ is bounded.

## 4. Entropy weight

Use the minimum of the baseline lengths $W_0$ over the bounded
number of comparable active shells in the path cost construction.
The preceding detection estimate applies to every path with
nonnegative payoff. The kernel square estimate of section 4 of
short flux chords works unchanged because $W_0/H\to\infty$.
For bounded active radii the original fixed-resolution argument
there still applies. This gives the same slab contradiction,
one-time equality and separate trajectory equality.

This is an analytical proof under auxiliary hypotheses. It has
not been checked in Lean and does not cover all targets in (H).
